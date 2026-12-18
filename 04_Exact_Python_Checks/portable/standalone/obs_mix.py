"""Root exact all-scale mixture optimizer using interval enclosure of BCC radius."""
from fractions import Fraction as Q
from pathlib import Path
from math import ceil
import json,sys
if not __debug__ or sys.version_info<(3,10):raise SystemExit('Python 3.10+ without -O')

K,a,b,m,c=map(Q,('181.9636','1.09','1.192','1.141','13.8324'))
cuts=list(map(Q,('.93','1','1.04','1.061','1.09','1.192')))
fee=list(map(Q,('77','38','25','18','8.4')))
lam0=Q('.99')
S=10**18
def out(l,h=None,n=S):return l*n//1,ceil((l if h is None else h)*n)
def poly(x,r,mass):
    k=sum(x*r>=v for v in cuts[:5])
    if k<5:return (mass*fee[k],0,0)
    if x*r<=b:return (mass*(325*m*m-c),-mass*650*r*m,mass*325*r*r)
    return (0,0,0)
def coeff(x,points):
    p,q,r=K,0,0
    for y,z in points:
        f,g,h=poly(x,y,z);p+=f;q+=g;r+=h
    return p,q,r
def val(p,x):
    a,b,c=p;return a+x*(b+x*c)
def argmin(p,l,h):
    a,b,c=p;assert c>=0
    return min(h,max(l,-b/(2*c))) if c else (l if b>=0 else h)
def pp(x):
    return val(poly(1,x,1),1)
def cuts_g(points):
    return [v/r for r,mass in points for v in cuts if v/r>=lam0]
def min_g(points,knots):
    vals=[(val(coeff(x,points),x),x,'point') for x in knots]+[(K,knots[-1],'tail')]
    for l,h in zip(knots,knots[1:]):
        c=coeff((l+h)/2,points); t=argmin(c,l,h)
        vals.append((val(c,t),t,'slab'))
    return min(vals)
def bcc_s(rho_l,rho_h,l,h):
    # Lower BCC pair-charge over every lambda in closed [l,h]; only nearest shell.
    r,s=l*rho_l,h*rho_h
    y=[pp(r),pp(s)]
    y += [pp(t) for t in cuts if r<=t<=s]
    if r<=m<=s:y.append(-c)
    if s>b>=r:y.append(pp(b))
    # Left limits at downward short jumps and the upward b-jump can never be
    # less than the values at the actual breakpoints; point b is near-inclusive.
    return K+8*min(y)
def exact_q(data,Dg,Db):

    assert data['R']==40 and data['width_milli']==75
    points=[(Q(x,10**12),Q(x*y,10**25)) for x,y in data['points']]
    hats=[(Q(x,10**12),Q(x*y,10**25)) for x,y in data['hats']]
    w=Q('.075')
    assert all((r-w)*lam0>b for r,_ in hats)
    assert data['R']*lam0>b and len(points)==44 and len(hats)==509
    # Primitive rays: (a_cell/2)^2 |p|² with p all even or all odd. n=3,4
    # are first two shells: evaluate sixth powers to avoid all radicals.
    rhoi,rhos=Q('1.0911236359717213'),Q('1.0911236359717215')
    assert rhoi**6<Q(27,16)<rhos**6
    assert (b/lam0)**3<2
    rg=sorted(set(cuts_g(points)+[lam0]))
    mn=min_g(points,rg);assert mn[0]<0
    print("root g global min E18",out(mn[0]),'argument E18',out(mn[1]),mn[2])
    def check(beta):
        # Insert both interval ends of every crossing and fine split in each
        # tiny active interval; independent endpoint minima close any cell
        # with positive slack. No sampling.
        X=sorted(set(rg+[v/r for r in (rhoi,rhos) for v in cuts if v/r>=lam0]))
        low=K
        for x in X:
            low=min(low,(1-beta)*val(coeff(x,points),x)+beta*bcc_s(rhoi,rhos,x,x))
        stack=[(l,h,0) for l,h in zip(X,X[1:])]
        while stack:
            l,h,n=stack.pop();mid=(l+h)/2;p=coeff(mid,points)
            gl=val(p,argmin(p,l,h))
            lower=(1-beta)*gl+beta*bcc_s(rhoi,rhos,l,h)
            if lower>0:low=min(low,lower);continue
            if n==14:return False,lower,l,h
            stack.extend(((l,mid,n+1),(mid,h,n+1)))
        return low>=0,low,len(X),None
    # Base 19:1 independently, then improve fraction without changing geometry.
    yes,z,n,_=check(Q(1,20));assert yes
    print('R55_ROOT_19_TO_1_PASS slack E18',out(z),'knots',n)
    yes,z,n,_=check(Q('.03179'))
    assert yes
    beta=Q('.03179')
    x=Q('.999594');bh=K+8*max(pp(x*rhoi),pp(x*rhos))
    gv=val(coeff(x,points),x)
    assert a<x*rhoi<x*rhos<m and Q('.03178')*bh+(1-Q('.03178'))*gv<0
    print('R55_ROOT_WEIGHT_BAND beta between .03178 and .03179; .03178 negative upper E18',out(Q('.03178')*bh+(1-Q('.03178'))*gv))
    lo=(1-beta)*Dg+beta*Db
    print('MIXED_PRICE_FLOOR_E24', lo*10**24//1,'min_slack_E18_lower',z*10**18//1,flush=True)
    assert lo>=Q('1.447786676504188376887407')
    return lo
