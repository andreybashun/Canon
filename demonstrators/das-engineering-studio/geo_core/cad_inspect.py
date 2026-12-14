"""OCCT diagnostics. No certified error envelope or CAD IN/OUT."""
from math import prod, pi
from OCP.BRep import BRep_Tool
from OCP.BRepAdaptor import BRepAdaptor_Surface
from OCP.BRepBndLib import BRepBndLib
from OCP.BRepCheck import BRepCheck_Analyzer
from OCP.BRepClass3d import BRepClass3d_SolidClassifier
from OCP.BRepGProp import BRepGProp
from OCP.Bnd import Bnd_Box
from OCP.GProp import GProp_GProps
from OCP.GeomAbs import GeomAbs_Plane, GeomAbs_Cylinder
from OCP.TopAbs import (TopAbs_SOLID, TopAbs_SHELL, TopAbs_FACE, TopAbs_REVERSED,
                        TopAbs_FORWARD, TopAbs_OUT)
from OCP.TopExp import TopExp_Explorer
from OCP.TopoDS import TopoDS
from OCP.TDF import TDF_Label, TDF_LabelSequence
from OCP.TDataStd import TDataStd_Name
from OCP.XCAFDoc import XCAFDoc_DocumentTool, XCAFDoc_ShapeTool as Tool

from geo_core.metrics import properties, approx
from geo_core.recipe import ROWS, FRAME

EPS = 1e-6  # diagnostic comparison in mm, mm^2 or mm^3, not a uniform bound


def near(x,y):
    return abs(x-y) <= EPS


def same(a,b):
    return len(a)==len(b) and all(near(x,y) for x,y in zip(a,b))


def name(label):
    attr = TDataStd_Name()
    if not label.FindAttribute(TDataStd_Name.GetID_s(),attr):
        raise ValueError('missing label name')
    return attr.Get().ToExtString()


def shapes(obj, kind):
    it = TopExp_Explorer(obj,kind)
    while it.More():
        yield it.Current()
        it.Next()


def bbox(shape):
    bounds = Bnd_Box()
    BRepBndLib.AddOptimal_s(shape,bounds,False,False)
    x,y,z,X,Y,Z = bounds.Get()
    return [x,X,y,Y,z,Z]


def mass(shape, surface=False):
    props = GProp_GProps()
    method = BRepGProp.SurfaceProperties_s if surface else BRepGProp.VolumeProperties_s
    method(shape,props)
    return props.Mass()


def face_record(face):
    surface = BRepAdaptor_Surface(face)
    sign = {TopAbs_FORWARD:1,TopAbs_REVERSED:-1}[face.Orientation()]
    data = dict(bounds=bbox(face), area=mass(face,True), tol=BRep_Tool.Tolerance_s(face))
    if surface.GetType() == GeomAbs_Plane:
        plane = surface.Plane()
        data.update(kind='plane', normal=[sign*x for x in plane.Axis().Direction().Coord()])
    elif surface.GetType() == GeomAbs_Cylinder:
        cylinder = surface.Cylinder()
        data.update(kind='cylinder', radius=cylinder.Radius(), outward=sign==1,
                    axis=cylinder.Axis().Direction().Coord(), yz=cylinder.Location().Coord()[1:])
    else:
        raise ValueError('unsupported actual surface')
    return data


def matches(face, patch):
    if patch['surface']=='plane':
        return (face['kind']=='plane' and same(face['normal'],patch['normal'])
                and same(face['bounds'],patch['support']))
    i,o = [r/4 for r in patch['radii_quarters']]
    l,h = patch['x']
    y,z = patch['center_yz']
    side = patch['surface']
    if side in ('X-','X+'):
        x = l if side=='X-' else h
        return (face['kind']=='plane' and same(face['normal'],[-1 if x==l else 1,0,0])
                and same(face['bounds'],[x,x,y-o,y+o,z-o,z+o])
                and near(face['area'],pi*(o*o-i*i)))
    r = i if side=='CYL-IN' else o
    return (face['kind']=='cylinder' and face['outward']==(r==o)
            and near(abs(face['axis'][0]),1) and same(face['yz'],[y,z])
            and same(face['bounds'],[l,h,y-r,y+r,z-r,z+r])
            and near(face['radius'],r) and near(face['area'],2*pi*r*(h-l)))


def inspect(doc, reverse=False):
    st = XCAFDoc_DocumentTool.ShapeTool_s(doc.Main())
    roots = TDF_LabelSequence()
    st.GetFreeShapes(roots)
    assert roots.Length()==1, roots.Length()
    root = roots.Value(1)
    assert Tool.IsAssembly_s(root) and name(root)==FRAME['product'], name(root)
    labels = TDF_LabelSequence()
    assert Tool.GetComponents_s(root,labels,False) and labels.Length()==12
    assert len(list(shapes(Tool.GetShape_s(root),TopAbs_SOLID)))==12
    order = list(range(1,13))
    if reverse:
        order.reverse()
    rows = {}
    refs = {}
    traversal = []
    for index in order:
        lab = labels.Value(index)
        definition = TDF_Label()
        assert Tool.GetReferredShape_s(lab,definition)
        raw = name(lab)
        print('occurrence',raw,name(definition))
        key,slot = raw.split('-')
        row, = [r for r in ROWS if r['id']==key]
        pn = name(definition)
        assert key not in rows and slot==row['slot'] and pn==row['pn']
        if pn in refs:
            assert refs[pn].IsEqual(definition)
        refs[pn] = definition
        traversal.append(key)
        t = Tool.GetLocation_s(lab).Transformation()
        tr = [t.Value(i,j) for i in range(1,4) for j in range(1,5)]
        shape = Tool.GetShape_s(lab)
        solid, = shapes(shape,TopAbs_SOLID)
        shell, = shapes(solid,TopAbs_SHELL)
        infinity = BRepClass3d_SolidClassifier(solid)
        infinity.PerformInfinitePoint(1e-7)
        vol,area = mass(shape),mass(shape,True)
        ev,ea = map(approx,properties(row))
        bounds = bbox(shape)
        checks = dict(valid=BRepCheck_Analyzer(shape).IsValid(),
                      closed=BRep_Tool.IsClosed_s(shell), orientation=infinity.State()==TopAbs_OUT,
                      placement=same(tr,row['placement']),bounds=same(bounds,row['bounds']),
                      volume=near(vol,ev),area=near(area,ea))
        mapping = {}
        unresolved = []
        faces = [face_record(TopoDS.Face_s(f)) for f in shapes(shape,TopAbs_FACE)]
        for face in reversed(faces) if reverse else faces:
            ids = [sid for sid,s in row['selectors'].items() if matches(face,s)]
            if len(ids)==1 and ids[0] not in mapping:
                mapping[ids[0]] = face
            else:
                unresolved.append(face)
        checks['selectors'] = not unresolved and set(mapping)==set(row['selectors'])
        rows[key] = dict(slot=slot,pn=pn,placement=tr,volume=vol,area=area,
                         expected_volume=ev,expected_area=ea,bounds=bounds,checks=checks,
                         revision_basis=row['revision'],source_ref=row['source'],
                         mapping=mapping,unmapped=unresolved,
                         missing=sorted(set(row['selectors'])-set(mapping)))
        print(key,len(faces),len(mapping),[k for k,v in checks.items() if not v])
    assert len(refs)==11
    v = sum(rows[k]['volume'] for k in sorted(rows))
    return dict(frame=FRAME,rows=rows,definitions=len(refs),sum_volume=v,
                sum_area=sum(rows[k]['area'] for k in sorted(rows)),
                sum_volume_over_E=v/3840000,union_measure='UNKNOWN', tolerance=EPS,
                correspondence='DIAGNOSTIC', guarantee='C_UNQUALIFIED',epsilon='UNKNOWN',
                status='PASS' if all(all(r['checks'].values()) for r in rows.values()) else 'FAIL'),traversal
