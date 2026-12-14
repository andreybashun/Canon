"""Exact closed bodies vs positive-width half-open queries (integer ticks)."""
from itertools import product

U = 1 << 15


def cell(path):
    if len(path) > 15 or any(d not in '01234567' for d in path):
        raise ValueError(path)
    lo = [-500*U]*3
    width = 1000*U
    for digit in path:
        width //= 2
        for axis in range(3):
            lo[axis] += ((int(digit) >> axis) & 1) * width
    return tuple((a, a+width, a+width == 500*U) for a in lo)


def axis_test(interval, low, high):
    a, b, closed = interval
    if a > high or b < low or (b == low and not closed):
        return 'OUT'
    return 'IN' if low <= a and b <= high else 'MAYBE'


def box_test(q, box):
    results = [axis_test(axis, box[2*i]*U, box[2*i+1]*U) for i,axis in enumerate(q)]
    return 'OUT' if 'OUT' in results else 'MAYBE' if 'MAYBE' in results else 'IN'


def covered(q, boxes):
    # Interior of each arrangement cell has constant membership. Closed finite
    # union covers their closures, including seams, iff it covers all interiors.
    centers2 = []
    for i,(a,b,_) in enumerate(q):
        cuts = sorted({a,b} | {n*U for box in boxes for n in box[2*i:2*i+2] if a<n*U<b})
        centers2.append([l+h for l,h in zip(cuts,cuts[1:])])
    return all(any(all(2*U*box[2*i] <= x <= 2*U*box[2*i+1]
                       for i,x in enumerate(point)) for box in boxes)
               for point in product(*centers2))


def squared(interval, center):
    a,b,right = interval
    a -= center*U
    b -= center*U
    low = max(a, -b, 0)**2
    return low, b>0 or right, max(a*a,b*b), a*a>=b*b or right


def classify(q, row, qualified=True):
    if not qualified:
        return 'MAYBE'
    if len(q)!=3 or any(type(a)!=int or type(b)!=int or a>=b or type(c)!=bool
                        for a,b,c in q):
        raise ValueError('positive intervals in integer ticks required')
    if 'boxes' in row:
        boxes = row['boxes'].values()
        states = {box_test(q, b) for b in boxes}
        if 'IN' in states or (len(boxes)>1 and 'MAYBE' in states and covered(q,boxes)):
            return 'IN'
        return 'OUT' if states == {'OUT'} else 'MAYBE'
    x = axis_test(q[0], *(a*U for a in row['axis_x']))
    if x == 'OUT':
        return x
    inner, outer = ((a*U//4)**2 for a in row['radii_quarters'])
    y,z = (squared(interval, c) for interval,c in zip(q[1:],row['center_yz']))
    lo, hi = y[0]+z[0], y[2]+z[2]
    if (lo > outer or (lo == outer and not (y[1] and z[1])) or
            hi < inner or (hi == inner and not (y[3] and z[3]))):
        return 'OUT'
    return 'IN' if x == 'IN' and inner <= lo and hi <= outer else 'MAYBE'
