from fractions import Fraction as F
from statistics import mean, median

T = 10
D0, M0 = F(1,5), F(1,10)

def trajectory(d, m, a, b, T=T):
    d, m = F(d), F(m)
    if min(d,m,b) < 0 or T < 0:
        raise ValueError('invalid state or parameter')
    path = [(d,m)]
    if max(d,m) >= 1:
        return F(0), path, 'initial'
    for k in range(T):
        ak = F(a(k))
        if ak < 0:
            raise ValueError('negative dissolution')
        dn, mn = d+ak*(1+m/2), m+b*(1+d)
        path.append((dn,mn))
        hits = [((1-x)/(y-x),name) for x,y,name in
                [(d,dn,'metal'),(m,mn,'mechanical')] if x < 1 <= y]
        if hits:
            u, cause = min(hits)
            return F(k)+u, path, cause
        d,m = dn,mn
    return None,path,'censored'

active = lambda k:F(1,10)
arrest = lambda k:F(1,10) if k < 2 else F(0)
restart = lambda k:F(1,10) if k < 2 or k >= 5 else F(0)
weak = lambda k:F(1,20)
zero = lambda k:F(0)
cases = [
 ('active-high',D0,M0,active,F(1,10),F(155769837,25746212),'mechanical'),
 ('arrest-high',D0,M0,arrest,F(1,10),F(3109,472),'mechanical'),
 ('active-low',D0,M0,active,F(1,20),F(11292394126,1626847461),'metal'),
 ('arrest-low',D0,M0,arrest,F(1,20),None,'censored'),
 ('restart-low',D0,M0,restart,F(1,20),F(10542587587,1102831893),'metal'),
 ('uncertain-deep',F(4,5),M0,weak,F(1,20),F(684907,190239),'metal'),
 ('uncertain-shallow',D0,M0,weak,F(1,20),None,'censored'),
 ('threshold-at-T',D0,M0,zero,F(3,40),F(10),'mechanical'),
 ('initial-failure',F(1),M0,zero,F(1,20),F(0),'initial'),
]
for name,d,m,a,b,expected,cause in cases:
    tau,path,c = trajectory(d,m,a,b)
    assert (tau,c)==(expected,cause), (name,tau,c,expected,cause)
    assert all(x1>=x0 and y1>=y0 for (x0,y0),(x1,y1) in zip(path,path[1:]))
    if name.startswith('arrest'):
        assert len({d for d,m in path[2:]})==1
    print(name, 'no crossing through T' if tau is None else f'{tau} = {float(tau):.9f}', c)
# Published endpoint transcription: FAA DOT/FAA/AR-95/108, Table 9.
Nf = {85:39600,91:25580,101:37300,102:97390}
assert (min(Nf.values()), max(Nf.values()), mean(Nf.values()), median(Nf.values())) == (25580,97390,49967.5,38450)
print('FAA sample:',Nf,'min/max/mean/median',min(Nf.values()),max(Nf.values()),mean(Nf.values()),median(Nf.values()))
# Exact-threshold contact is not a censored case, even at T.
# Negative: g(t)=(t-1)^2 vs g(t)+delta, one touch, other no crossing.
assert trajectory(D0,M0,zero,F(3,40))[0]==T
print('PASS 9 trajectory cases; FAA arithmetic PASS')
