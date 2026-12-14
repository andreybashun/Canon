"""Exact results [a,b,d] stand for (a+b*pi)/d. Floats for display only."""
from itertools import combinations, product
from math import prod, pi

E = (0,240,0,100,0,160)
J = (2,238,2,98,2,158)
ZONES = dict(J=J, Z_low=(2,238,60,98,2,80), Z_high=(2,238,60,98,80,158))


def intersect(a,b):
    return tuple((min if i%2 else max)(x,y) for i,(x,y) in enumerate(zip(a,b)))


def lengths(b):
    return [h-l for l,h in zip(b[::2],b[1::2])]


def volume(b):
    return prod(max(0,w) for w in lengths(b))


def mount(boxes, zone):
    # Exact inclusion/exclusion, six internal AABBs, including coaxial overlap.
    total = 0
    for n in range(1,len(boxes)+1):
        for group in combinations(boxes,n):
            b = zone
            for item in group:
                b = intersect(b,item)
            total += (-1)**(n+1)*volume(b)
    return total


def approx(v):
    a,b,d = v
    return (a+pi*b)/d


def properties(row):
    if 'boxes' in row:
        v = sum(map(volume,row['boxes'].values()))
        area = sum(prod(w for w in lengths(s['support']) if w)
                   for s in row['selectors'].values())
        return [v,0,1], [area,0,1]
    a,b = row['radii_quarters']
    length = row['axis_x'][1]-row['axis_x'][0]
    return [0,length*(b*b-a*a),16], [0,2*(b*b-a*a)+8*length*(a+b),16]


def contacts(rows):
    faces = {}
    for left,right in combinations(rows,2):
        a,b = left['bounds'],right['bounds']
        if volume(intersect(a,b)):
            assert (left['id'],right['id']) == ('O11','O12')
            assert left['center_yz'] == right['center_yz']
            assert left['radii_quarters'][1] < right['radii_quarters'][0]
        if min(lengths(intersect(a,b))) < 0 or 'boxes' not in left or 'boxes' not in right:
            continue
        for (u,f),(v,g) in product(left['selectors'].items(),right['selectors'].items()):
            if f['normal'] != tuple(-x for x in g['normal']):
                continue
            patch = intersect(f['support'],g['support'])
            widths = lengths(patch)
            if min(widths)==0 and widths.count(0)==1:
                faces[u+'|'+v] = dict(support=patch, mm2=prod(x for x in widths if x))
    return faces


def metrics(rows):
    parts = {}
    for row in rows:
        v,a = properties(row)
        parts[row['id']] = dict(volume=v,area=a,V_mm3=approx(v),A_mm2=approx(a))
    def total(prop, items):
        terms = [parts[r['id']][prop] for r in items]
        return [sum(x*16//d for x,_,d in terms),sum(y*16//d for _,y,d in terms),16]
    v = total('volume',rows)
    a = total('area',rows)
    patches = contacts(rows)
    area = sum(item['mm2'] for item in patches.values())
    boxes = [r['bounds'] for r in rows[6:]]
    assert all(intersect(b,J)==b for b in boxes)
    zones = {}
    for name,z in ZONES.items():
        m = mount(boxes,z)
        if name != 'J':
            assert m == 0
        mat = total('volume',rows[6:]) if name=='J' else [0,0,1]
        zones[name] = dict(bounds=z, volume=volume(z), material=mat,
                           mount_union=m, phi_mount=m/volume(z), phi_material=approx(mat)/volume(z),
                           service='UNKNOWN', clearance_volume='UNKNOWN',
                           count=sum(volume(intersect(b,z))>0 for b in boxes))
    gaps = {'IF-GAP-4':boxes[3][0]-boxes[2][1],
            'IF-GAP-1-A':boxes[2][2]-rows[0]['bounds'][3],
            'IF-GAP-1-B':boxes[3][2]-rows[0]['bounds'][3],
            'IF-GAP-025':(rows[11]['radii_quarters'][0]-rows[10]['radii_quarters'][1])/4}
    return dict(parts=parts, representation='[a,b,d]=(a+b*pi)/d', envelope=E, V_E=volume(E),
                volume=v, V_mm3=approx(v), phi_V=approx(v)/volume(E),
                range_8_15=(100*(v[0]+3*v[1])>=8*v[2]*volume(E) and
                            100*(v[0]+4*v[1])<=15*v[2]*volume(E)),
                phi_int=zones['J']['phi_material'], zones=zones, gaps_mm=gaps,
                area=a, A_parts=approx(a), A_parts_per_V_E=approx(a)/volume(E),
                A_union_exact=[a[0]-2*area*a[2],a[1],a[2]], A_union=approx(a)-2*area,
                A_exterior=2*(240*100+240*160+100*160), A_IF_geometric=area,
                A_IF_per_V_E=area/volume(E), contact_patches=patches, IF_physical='UNKNOWN',
                edge_index='NOT_RUN', point_index='NOT_RUN', B_d='NOT_RUN')
