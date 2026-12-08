"""Create portable, synthetic SOL101 input decks; does not invoke a solver.

Standard-library Python 3 only. All numeric inputs are in case.json.
The package checks geometry/load construction, not Nastran execution or stress
convergence. Run with --refine 2 to subdivide every spatial interval once.
"""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path


CORNERS = ((-1,-1,-1),(1,-1,-1),(1,1,-1),(-1,1,-1),
           (-1,-1,1),(1,-1,1),(1,1,1),(-1,1,1))


def subdivide(axis, factor):
    return [a+(b-a)*i/factor for a,b in zip(axis,axis[1:])
            for i in range(factor)] + [axis[-1]]


def real(value):
    s = format(float(value), '.10g').upper()
    return s if '.' in s or 'E' in s else s+'.'


def det3(j):
    return (j[0][0]*(j[1][1]*j[2][2]-j[1][2]*j[2][1])
            -j[0][1]*(j[1][0]*j[2][2]-j[1][2]*j[2][0])
            +j[0][2]*(j[1][0]*j[2][1]-j[1][1]*j[2][0]))


def hexa_gauss_determinants(points):
    a = 1/math.sqrt(3)
    for xi,eta,zeta in itertools.product((-a,a),repeat=3):
        derivatives = [(sx*(1+sy*eta)*(1+sz*zeta)/8,
                        sy*(1+sx*xi)*(1+sz*zeta)/8,
                        sz*(1+sx*xi)*(1+sy*eta)/8)
                       for sx,sy,sz in CORNERS]
        j = [[sum(point[p]*derivative[q]
                  for point,derivative in zip(points,derivatives))
              for q in range(3)] for p in range(3)]
        yield det3(j)


def build(cfg, case, factor):
    g,mat = cfg['geometry'],cfg['material']
    lx,ly,t = g['length_x_mm'],g['width_y_mm'],g['thickness_mm']
    r,h = g['pit_radius_mm'],case['pit_depth_mm']
    if not (0 <= h < t and 0 < r < min(lx,ly)/2):
        raise ValueError('Invalid thickness, pit depth, or pit radius')
    pos = cfg['mesh']['positive_axis_mm']
    if pos[0] != 0 or pos[-1] != lx/2 or lx != ly:
        raise ValueError('This benchmark uses equal X/Y dimensions and a symmetric axis')
    axis = subdivide([-v for v in pos[:0:-1]]+pos, factor)
    levels = subdivide(cfg['mesh']['through_thickness_fractions'], factor)
    if any(b<=a for a,b in zip(axis,axis[1:])):
        raise ValueError('Axis must increase strictly')
    if levels[0] != 0 or levels[-1] != 1 or any(b<=a for a,b in zip(levels,levels[1:])):
        raise ValueError('Thickness fractions must span 0 to 1 and increase')
    nx,ny,nz = len(axis),len(axis),len(levels)
    def gid(i,j,k):
        return 1+(i*ny+j)*nz+k
    def height(x,y):
        s = 1-(x*x+y*y)/(r*r)
        return t-h*s*s if s>0 else t
    nodes = {}
    for i,x in enumerate(axis):
        for j,y in enumerate(axis):
            for k,s in enumerate(levels):
                nodes[gid(i,j,k)] = (x,y,s*height(x,y))
    elements = []
    for i in range(nx-1):
        for j in range(ny-1):
            for k in range(nz-1):
                elements.append((gid(i,j,k),gid(i+1,j,k),gid(i+1,j+1,k),gid(i,j+1,k),
                                 gid(i,j,k+1),gid(i+1,j,k+1),gid(i+1,j+1,k+1),gid(i,j+1,k+1)))
    jac_min,volume = math.inf,0.0
    for elem in elements:
        if len(set(elem)) != 8:
            raise ValueError('Repeated node in an element')
        determinants = list(hexa_gauss_determinants([nodes[n] for n in elem]))
        jac_min = min(jac_min,*determinants)
        volume += sum(determinants)
    if jac_min <= 0:
        raise ValueError('Non-positive Jacobian at a checked Gauss point')
    # Consistent force weights for each rectangular end-face bilinear element.
    sigma = cfg['loading']['normal_traction_x_MPa']
    forces = {}
    for j in range(ny-1):
        for k in range(nz-1):
            area = (axis[j+1]-axis[j])*t*(levels[k+1]-levels[k])
            ids=(gid(nx-1,j,k),gid(nx-1,j+1,k),gid(nx-1,j+1,k+1),gid(nx-1,j,k+1))
            for n in ids:
                forces[n]=forces.get(n,0.0)+sigma*area/4
    total_force=sum(forces.values())
    moment_y=sum((nodes[n][2]-t/2)*f for n,f in forces.items())
    moment_z=sum(-nodes[n][1]*f for n,f in forces.items())
    if not math.isclose(total_force,sigma*ly*t,rel_tol=1e-12):
        raise ValueError('Incorrect resultant force')
    if abs(moment_y)>1e-9 or abs(moment_z)>1e-9:
        raise ValueError('Unexpected load moment about the block centre')
    anchor_a,anchor_b=gid(0,0,0),gid(0,ny-1,0)
    left=[gid(0,j,k) for j in range(ny) for k in range(nz)]
    # Generated free-field bulk data. Vendor parser acceptance is a run-time gate.
    lines=['$ CANON NX-MECH-01: SYNTHETIC; NOT A B737 AIRCRAFT MODEL',
           '$ Units: mm, N, MPa. Linear elasticity only. Solver not run by generator.',
           'SOL 101','CEND','TITLE = CANON '+case['name'].upper(),
           'ECHO = NONE','SUBCASE 1','  SPC = 1','  LOAD = 10',
           '  DISPLACEMENT = ALL','  STRESS = ALL','  SPCFORCES = ALL',
           '  OLOAD = ALL','BEGIN BULK','PARAM,POST,-1',
           'MAT1,1,'+real(mat['E_MPa'])+',,'+real(mat['nu']),
           'PSOLID,1,1']
    for n,(x,y,z) in nodes.items():
        lines.append(','.join(['GRID',str(n),'',real(x),real(y),real(z)]))
    for eid,elem in enumerate(elements,1):
        cont='+C'+str(eid)
        lines.append(','.join(['CHEXA',str(eid),'1']+[str(n) for n in elem[:6]]+[cont]))
        lines.append(','.join([cont]+[str(n) for n in elem[6:]]))
    for n in left:
        lines.append('SPC,1,'+str(n)+',1,0.')
    lines += ['SPC,1,'+str(anchor_a)+',23,0.','SPC,1,'+str(anchor_b)+',3,0.']
    for n,f in sorted(forces.items()):
        lines.append(','.join(['FORCE','10',str(n),'0',real(f),'1.','0.','0.']))
    lines.append('ENDDATA')
    deck='\n'.join(lines)+'\n'
    removed_exact=math.pi*r*r*h/3
    removed_mesh=lx*ly*t-volume
    mid=axis.index(0.0)
    section_area=sum((axis[j+1]-axis[j])*(height(0,axis[j])+height(0,axis[j+1]))/2
                     for j in range(ny-1))
    actual_depth=t-nodes[gid(mid,mid,nz-1)][2]
    if not math.isclose(actual_depth,h,abs_tol=1e-12):
        raise ValueError('Centre depth differs from requested depth')
    report={
        'name':case['name'],'solver_status':'NOT_RUN','refinement_factor':factor,
        'nodes':len(nodes),'CHEXA8_elements':len(elements),'gauss_points_checked_per_element':8,
        'min_checked_jacobian_mm3':jac_min,'min_thickness_mm':t-h,
        'requested_depth_mm':h,'actual_mesh_depth_mm':actual_depth,
        'radius_mm':r,'h_over_diameter':h/(2*r),
        'mesh_volume_mm3':volume,'analytic_removed_volume_mm3':removed_exact,
        'mesh_removed_volume_mm3':removed_mesh,
        'removed_volume_relative_discretization_error':None if h==0 else abs(removed_mesh-removed_exact)/removed_exact,
        'analytic_section_x0_area_mm2':ly*t-16*r*h/15,
        'mesh_section_x0_area_mm2':section_area,
        'sum_force_x_N':total_force,'load_moment_about_centre_Nmm':[0.0,moment_y,moment_z],
        'anchor_A_grid':anchor_a,'anchor_B_grid':anchor_b,
        'stress_convergence_status':'NOT_RUN','vendor_parser_status':'NOT_RUN',
        'deck_sha256':hashlib.sha256(deck.encode()).hexdigest()
    }
    if h==0:
        if not math.isclose(volume,lx*ly*t,rel_tol=1e-10):
            raise ValueError('Flat mesh volume mismatch')
        report['analytic_flat_reference_not_solver_result']={
            'sigma_xx_MPa':sigma,'other_stress_components_MPa':0.0,
            'end_extension_mm':sigma*lx/mat['E_MPa'],
            'width_change_mm':-mat['nu']*sigma*ly/mat['E_MPa'],
            'thickness_change_mm':-mat['nu']*sigma*t/mat['E_MPa'],
            'reaction_x_N':-sigma*ly*t,
            'strain_energy_Nmm':0.5*sigma*ly*t*sigma*lx/mat['E_MPa']
        }
    return deck,report


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case',type=Path,default=Path(__file__).with_name('case.json'))
    parser.add_argument('--out',type=Path,default=Path(__file__).with_name('generated'))
    parser.add_argument('--refine',type=int,default=1)
    args=parser.parse_args()
    if args.refine<1 or args.refine>4:
        parser.error('--refine must be 1 through 4')
    cfg=json.loads(args.case.read_text(encoding='utf-8'))
    args.out.mkdir(parents=True,exist_ok=True)
    reports=[]
    for case in cfg['geometry']['cases']:
        deck,report=build(cfg,case,args.refine)
        (args.out/(case['name']+'.dat')).write_text(deck,encoding='ascii',newline='\n')
        reports.append(report)
    output={'case_id':cfg['id'],'preflight_status':'PASS',
            'execution_status':'NO_NASTRAN_EXECUTION',
            'case_file_sha256':hashlib.sha256(args.case.read_bytes()).hexdigest(),
            'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'meaning':'Geometry, load construction, and analytic reference only; no CAE solution or life prediction.',
            'cases':reports}
    (args.out/'preflight.json').write_text(json.dumps(output,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'preflight':'PASS','solver':'NOT_RUN','out':str(args.out.resolve()),
                      'cases':[{'name':r['name'],'nodes':r['nodes'],'elements':r['CHEXA8_elements'],
                                'min_jacobian':r['min_checked_jacobian_mm3'],
                                'removed_volume_error':r['removed_volume_relative_discretization_error']}
                               for r in reports]},ensure_ascii=False))


if __name__=='__main__':
    main()
