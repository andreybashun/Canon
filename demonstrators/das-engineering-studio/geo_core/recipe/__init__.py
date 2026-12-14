"""CAD-REF-R1, passport 02. Boxes use (xmin,xmax,ymin,ymax,zmin,zmax) mm."""
from itertools import product

FRAME = dict(product='GEO-CAD-01', type='GEO-CAD-01-T', release='CAD-REF-R1',
             asset='TEST-GEO-01', configuration='CFG-R1', unit='mm',
             root='GEO-CAD-T1', datum='GEO-CAD-F1', minimum=[-500]*3, length=1000,
             octant='x+2y+4z', ownership='[lo,hi) except root max',
             axes=['tail', 'up', 'port'], parent_material=False, complete_mask=4095)
IDENTITY = (1,0,0,0, 0,1,0,0, 0,0,1,0)
T1 = (1,0,0,80, 0,1,0,3, 0,0,1,90)
T2 = (0,0,1,104, 0,1,0,3, -1,0,0,110)
AGG = (0,20,0,12,0,10)
BOXES = {
    1: (0,240,0,2,0,160), 2: (0,240,98,100,0,160),
    3: (0,240,2,98,0,2), 4: (0,240,2,98,158,160),
    5: (0,2,2,98,2,158), 6: (238,240,2,98,2,158),
    8: (130,134,2,20,2,158), 9: AGG, 10: AGG,
}
FEET = dict(F1=(40,90,2,6,20,30), F2=(40,90,2,6,50,60), BR=(40,90,6,14,20,60))
SIDES = ('X-', 'X+', 'Y-', 'Y+', 'Z-', 'Z+')


def transform(box, t):
    vertices = list(product(box[:2], box[2:4], box[4:]))
    bounds = []
    for i in (0, 4, 8):
        coords = [sum(t[i+j]*v[j] for j in range(3)) + t[i+3] for v in vertices]
        bounds.extend((min(coords), max(coords)))
    return tuple(bounds)


def make(i):
    key = f'O{i:02}'
    pn = 'P-AGG' if i in (9, 10) else f'P{i:02}'
    t = {9:T1, 10:T2}.get(i, IDENTITY)
    row = dict(id=key, slot=f'S{i:02}', pn=pn, revision='g1', source='passport/2/'+key,
               placement=t, selectors={})
    if i in (11, 12):
        x0, x1, inner4, outer4 = (190,220,0,20) if i == 11 else (192,218,21,36)
        r = outer4 // 4
        row.update(axis_x=(x0,x1), center_yz=(50,80), radii_quarters=(inner4,outer4),
                   bounds=(x0,x1,50-r,50+r,80-r,80+r))
        for name in ['X-', 'X+', 'CYL-OUT'] + (['CYL-IN'] if inner4 else []):
            row['selectors'][key+'/'+name] = dict(surface=name, x=(x0,x1),
                center_yz=(50,80), radii_quarters=(inner4, outer4))
        return row
    local = FEET if i == 7 else {'':BOXES[i]}
    world = {k: transform(box, t) for k,box in local.items()}
    row.update(local=local, boxes=world, bounds=tuple(
        (max if j%2 else min)(b[j] for b in world.values()) for j in range(6)))
    for part, box in local.items():
        for j, side in enumerate(SIDES):
            if part in ('F1','F2') and side == 'Y+':
                continue
            patch = list(box)
            patch[j^1] = patch[j]
            if part == 'BR' and side == 'Y-':
                patch[4:] = [30,50]
            name = '/'.join(filter(None, [key,part,side]))
            normal = tuple(t[k+j//2]*(2*(j%2)-1) for k in (0,4,8))
            row['selectors'][name] = dict(surface='plane', support=transform(patch,t),
                                           normal=normal)
    return row


ROWS = tuple(map(make, range(1,13)))


def inventory(rows):
    ordered = sorted(rows, key=lambda r: r['id'])
    return dict(frame=FRAME, rows=ordered, complete=ordered == list(ROWS))
