"""Independent transcription of 02, CAD-REF-R1. No production imports."""
from itertools import product
from math import prod

# mm, global frame. O07 cross-section is full rectangle minus an open notch.
LIMITS = [(0,240,0,2,0,160),(0,240,98,100,0,160),
          (0,240,2,98,0,2),(0,240,2,98,158,160),
          (0,2,2,98,2,158),(238,240,2,98,2,158),
          (40,90,2,14,20,60),(130,134,2,20,2,158),
          (80,100,3,15,90,100),(104,114,3,15,90,110),
          (190,220,45,55,75,85),(192,218,41,59,71,89)]
UNIT = 32768


def regular(path):
    denominator = 2**len(path)
    indices = [int('0'+''.join(str((int(c)//weight)%2) for c in path),2)
               for weight in (1,2,4)]
    return tuple(((1000*i-500*denominator)*UNIT//denominator,
                  (1000*(i+1)-500*denominator)*UNIT//denominator,
                  i+1 == denominator) for i in indices)


def reference(q, number):
    bounds = LIMITS[number-1]
    # Clip against the outer box. Test the notch directly rather than
    # subdividing by every primitive plane.
    clipped = []
    full = True
    for (a,b,end),l,h in zip(q,bounds[::2],bounds[1::2]):
        lo,hi = max(a,l*UNIT), min(b,h*UNIT)
        if lo>hi or (lo==hi==b and not end):
            return 'OUT'
        clipped.append((lo,hi,hi<b or end))
        full &= (a,b)==(lo,hi)
    if number==7:
        (_,_,_), (a,b,c), (d,e,f) = clipped
        if (b<6*UNIT or (b==6*UNIT and not c)) and d>30*UNIT and (
                e<50*UNIT or (e==50*UNIT and not f)):
            return 'OUT'
        full &= a>=6*UNIT or e<=30*UNIT or d>=50*UNIT
    if number>=11:
        # Enumerate critical points of the separable quadratic on the closure.
        candidates = []
        for (a,b,end),origin in zip(q[1:],(50,80)):
            pivot = origin*UNIT
            values = {a,b}
            if a<=pivot<=b:
                values.add(pivot)
            candidates.append([((x-pivot)**2*16, x!=b or end) for x in values])
        table = [(u+v,p and r) for (u,p),(v,r) in product(*candidates)]
        low,high = [(0,400),(441,1296)][number-11]
        low *= UNIT**2
        high *= UNIT**2
        if all(x<low or (x==low and not hit) for x,hit in table) or all(
                x>high or (x==high and not hit) for x,hit in table):
            return 'OUT'
        full &= all(low<=x<=high for x,_ in table)
    return 'IN' if full else 'MAYBE'


def fixtures():
    for digits in product('01234567',repeat=3):
        path = ''.join(digits)
        yield path, regular(path)
    for box in LIMITS:
        for point in product(*zip(box[::2],box[1::2])):
            for depth in (9,15):
                indices = [(n+500)*2**depth//1000 for n in point]
                path = ''.join(str(sum(((x>>bit)&1)*2**i for i,x in enumerate(indices)))
                               for bit in reversed(range(depth)))
                yield path,regular(path)
    # Six quarter-mm endpoints per fixture, start included, stop excluded.
    for ends in [(160,170,20,28,84,100),(160,170,8,24,120,200),
                 (160,170,8,24,121,200),(160,170,24,28,121,200),
                 (760,800,176,180,320,324),(760,800,220,224,320,324),
                 (768,800,200,201,320,321),(768,800,221,222,320,321),
                 (768,800,178,179,320,322),(768,800,236,237,320,321),
                 (0,4,-4,0,0,4),(0,4,8,12,0,4),(400,416,16,20,360,368)]:
        q = tuple((l*8192,h*8192,False) for l,h in zip(ends[::2],ends[1::2]))
        yield None,q


def analytic_expected():
    values = {}
    for i,box in enumerate(LIMITS,1):
        x,y,z = [b-a for a,b in zip(box[::2],box[1::2])]
        v,area = [x*y*z,0,1],[2*(x*y+y*z+z*x),0,1]
        if i==7:
            v,area = [20000,0,1],[6400,0,1]
        if i==11:
            v,area = [0,750,1],[0,350,1]
        if i==12:
            v,area = [0,11115,8],[0,6783,8]
        values[f'O{i:02}'] = [v,area]
    return values
