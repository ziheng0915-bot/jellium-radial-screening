"""Independent angular-share proof checks. Python 3.10+; no optimization imports."""
from fractions import Fraction as Q
from math import factorial
from hashlib import sha256
from pathlib import Path
import json,sys
if not __debug__:raise SystemExit('no -O')
d,a,m,h,eta,v=map(Q,['.68269','1.075','1.173','.542636486829','.6459','1.122'])
pl=Q('3.14159265358979')
ph=Q('3.14159265358980')
def atan(t,n):return sum(Q((-1)**j,(2*j+1)*t**(2*j+1)) for j in range(n+1))
assert pl<16*atan(5,13)-4*atan(239,12)<16*atan(5,12)-4*atan(239,13)<ph
def cos(x,n):
    assert 0<x<3
    return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(n+1))
def cos_hi(x):return cos(x,10)
def cos_lo(x):return cos(x,9)
def forward(u,L,ell,g,Y,Z,H):
    assert h*h>eta*eta*(1-h*h) and 0<h<1 and 0<eta
    Z0=(m*m-a*a)/(2*u)
    assert 0<Z<Z0<u/2
    # Convexity at the two radial endpoints and then both axial endpoints
    for z in (Z,Z0):
        R2=m*m-(u/2+z)**2
        D=m*m-u*u/2-u*z
        assert R2>0 and D>0 and D*D<(eta*u)**2*R2
    assert 0<L<H and L*L+Z*Z-u*u/4-eta*u*L<0
    assert H*H>m*m-u*u/4 and L*L+(u/2-Z)**2>ell*ell
    V=4*Z*Z+(H-L)**2
    top=2*ph-4*g
    assert 0<g<2*pl/5 and 6*g>2*ph and 2*ph/5<top<pl
    assert V+2*H*H*(1-cos_lo(g))<Q('1.08')**2
    assert V+2*H*H*(1-cos_lo(top))<Y*Y
def reverse():
    # All five schemes, even the lowest u and ell, on [1.162,1.78].
    ell,u=Q('1.095'),Q('1.09')
    W=m*m-ell*ell
    edges=[Q('1.162')+i*Q('.618')/4 for i in range(5)]
    cs=[];ds=[]
    for p,q in zip(edges,edges[1:]):
        L=ell*ell-q*q/4;H=m*m-p*p/4
        assert W<2*p*p and 0<L<H
        V=(W/p)**2+W*W/(4*L)
        x=1-v*v/(2*L);y=1-(u*u-V)/(2*H);z=1-(d*d-V)/(2*H)
        assert -1<x<y<z<1
        cs.append(cos_lo(2*ph/10)-z)
        ds.append((1-x*x)*(1-y*y)-(z-x*y)**2)
    assert min(cs)>0 and min(ds)>0
    print('4 reverse slabs; minimum cap/degree margins floor E12',int(min(cs)*10**12),int(min(ds)*10**12))
base=json.loads((Path(__file__).resolve().parent/'data'/'geom_rates.json').read_text())
choice=[(1096,1249),(1099,1245),(1099,1246),(1099,1247)]
ix={int(Q(z['u'])*1000):z for z in base}
zH={1096:('0.0592','1.037124'),1099:('0.0521','1.03633')}
def verify():
    result=[]
    reverse()
    for u,t0 in choice:
        z=ix[u];L=Q(z['L']);Y=Q(z['Y']);t=Q(t0,1000)
        forward(Q(z['u']),L,Q(z['ell']),Q(z['gamma']),Y,*map(Q,zH[u]))
        D=2*pl-5*t
        assert 0<D<1 and 0<t<2*pl/5
        rates=list(map(Q,[0]))+[Q(w,20) for w in z['rates20'][:-1]]
        cuts=[]
        for w in rates:
            x=t+w*D
            lo=2*L*L*(1-cos_hi(x));hi=2*L*L*(1-cos_lo(x))
            k=isqrt(lo.numerator*10**10//lo.denominator)
            assert Q(k,10**5)**2<lo<=hi<Q(k+1,10**5)**2
            cuts.append(k)
        assert len(cuts)==12 and cuts[0]>=116200 and Q(cuts[-1],10**5)<Y and cuts==sorted(set(cuts))
        result.append(dict(u=u,theta=t0,cutsE5=cuts,rates20=z['rates20'],Y=z['Y'],eligible=z['eligible']))
        print('theta',u,t0,'cuts',cuts,'eligible',len(z['eligible']))
    return result

from math import isqrt
