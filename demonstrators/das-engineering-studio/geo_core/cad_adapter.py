"""One XCAF assembly, named NAUO occurrences, one frozen export."""
import json
from OCP.BinXCAFDrivers import BinXCAFDrivers
from OCP.BRepAlgoAPI import BRepAlgoAPI_Cut, BRepAlgoAPI_Fuse
from OCP.BRepPrimAPI import BRepPrimAPI_MakeBox, BRepPrimAPI_MakeCylinder
from OCP.BRepTools import BRepTools
from OCP.gp import gp_Ax2, gp_Pnt, gp_Dir, gp_Trsf
from OCP.IFSelect import IFSelect_RetDone
from OCP.Interface import Interface_Static
from OCP.PCDM import PCDM_SS_OK
from OCP.STEPCAFControl import STEPCAFControl_Reader, STEPCAFControl_Writer
from OCP.STEPControl import STEPControl_AsIs
from OCP.TCollection import TCollection_ExtendedString as Ext
from OCP.TDataStd import TDataStd_Name
from OCP.TDocStd import TDocStd_Document
from OCP.TopLoc import TopLoc_Location
from OCP.XCAFApp import XCAFApp_Application
from OCP.XCAFDoc import XCAFDoc_DocumentTool, XCAFDoc_ShapeTool as Tool
from geo_core.recipe import FRAME, ROWS, inventory
from geo_core.cad_inspect import inspect
from geo_core.basis import CONF, sha, save, M
from geo_core.predicates import cell, classify


def make_shape(row):
    if 'local' in row:
        boxes = []
        for x,X,y,Y,z,Z in row['local'].values():
            boxes.append(BRepPrimAPI_MakeBox(gp_Pnt(x,y,z),X-x,Y-y,Z-z).Shape())
        result = boxes.pop()  # BR first, preserve coplanar subdivisions
        for foot in boxes:
            op = BRepAlgoAPI_Fuse(result,foot)
            assert op.IsDone()
            result = op.Shape()
        return result
    x,X = row['axis_x']
    axis = gp_Ax2(gp_Pnt(x,*row['center_yz']),gp_Dir(1,0,0))
    inner,outer = row['radii_quarters']
    body = BRepPrimAPI_MakeCylinder(axis,outer/4,X-x).Shape()
    if not inner:
        return body
    bore = BRepPrimAPI_MakeCylinder(axis,inner/4,X-x).Shape()
    op = BRepAlgoAPI_Cut(body,bore)
    assert op.IsDone()
    return op.Shape()


def document():
    app = XCAFApp_Application.GetApplication_s()
    BinXCAFDrivers.DefineFormat_s(app)
    doc = TDocStd_Document(Ext('BinXCAF'))
    app.InitDocument(doc)
    return app,doc


def options(driver):
    driver.SetNameMode(True)
    driver.SetColorMode(False)
    driver.SetLayerMode(False)
    driver.SetPropsMode(False)
    assert Interface_Static.SetCVal_s('xstep.cascade.unit','MM')


def export(out, recipe):
    digest = save(out/'source.json',inventory(ROWS))
    assert digest == sha(recipe/'recipe.json')
    app,doc = document()
    st = XCAFDoc_DocumentTool.ShapeTool_s(doc.Main())
    Tool.SetAutoNaming_s(False)
    root = st.NewShape()
    definitions = {}
    for row in ROWS:
        pn = row['pn']
        if pn not in definitions:
            part = st.AddShape(make_shape(row),False)
            TDataStd_Name.Set_s(part,Ext(pn))
            definitions[pn] = part
        t = gp_Trsf()
        t.SetValues(*row['placement'])
        ref = st.AddComponent(root,definitions[pn],TopLoc_Location(t))
        TDataStd_Name.Set_s(ref,Ext(row['id']+'-'+row['slot']))
    st.UpdateAssemblies()
    TDataStd_Name.Set_s(root,Ext(FRAME['product']))
    report,order = inspect(doc)
    save(out/'constructed.json',report)
    if report['status']!='PASS':
        return dict(status='FAIL',traversal=order)
    assert BRepTools.Write_s(Tool.GetShape_s(root),str(out/'assembly.brep'))
    assert app.SaveAs(doc,Ext(str(out/'assembly.xbf')))==PCDM_SS_OK
    writer = STEPCAFControl_Writer()
    options(writer)
    assert Interface_Static.SetCVal_s('write.step.schema','AP214IS')
    assert Interface_Static.SetCVal_s('write.step.unit','MM')
    assert writer.Transfer(doc,STEPControl_AsIs)
    assert writer.Write(str(out/'assembly.step'))==IFSelect_RetDone
    frozen = {}
    for filename in ('assembly.brep','assembly.xbf','assembly.step','source.json'):
        p = out/filename
        assert 0 < p.stat().st_size < 32*M
        p.chmod(0o444)
        frozen[filename] = sha(p)
    save(out/'frozen.json',frozen)
    return dict(status='PASS',scope='constructed diagnostics and export',frozen=frozen,
                traversal=order, C02='BLOCKED',C03='BLOCKED')


def read_step(out, source, reverse):
    frozen = json.loads((source/'frozen.json').read_bytes())
    assert all(sha(source/name)==digest for name,digest in frozen.items())
    assert save(out/'basis.json',inventory(ROWS))==frozen['source.json']
    step = source/'assembly.step'
    assert step.stat().st_size < 32*M
    app,doc = document()
    reader = STEPCAFControl_Reader()
    options(reader)
    assert reader.ReadFile(str(step))==IFSelect_RetDone
    assert reader.Transfer(doc)
    assert sha(step)==frozen['assembly.step']
    report,order = inspect(doc,reverse)
    queries = {p:{k:classify(cell(p),report['rows'][k],qualified=False)
                  for k in order} for p in CONF['cad_queries']}
    canonical = dict(report=report,policy=CONF,frozen=frozen,classification=queries,
                     scope='unqualified C, no definite material claims')
    digest = save(out/'canonical.json',canonical)
    return dict(status=report['status'],canonical=digest,traversal=order,
                expected='12 named occurrences, 11 definitions, exact inventory mapping, MAYBE',
                frozen=frozen,classification='C_UNQUALIFIED')
