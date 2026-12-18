"""R73 SA4: test §6 geometry, boundary accounting, payments. Upstream screen and §5 are premises."""
from fractions import Fraction as F
from math import ceil, floor, comb, factorial
from pathlib import Path
import sys
if not __debug__ or sys.version_info < (3,10): raise SystemExit('requires Python 3.10+ without -O')
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import screen, geometry, ledger
def fs(s): return tuple(map(F,s.split()))
def pair(x,y): return sum((i-j)**2 for i,j in zip(x,y))
def bracket(v): return floor(v*10**24), ceil(v*10**24)
def arctan(n,k): return sum(F((-1)**i,n**(2*i+1)*(2*i+1)) for i in range(k))
pi1,pi2=fs('3.141592653589793238462643383279 3.141592653589793')
assert pi2<pi1<16*arctan(5,32)-4*arctan(239,33)
a,b,h,H,u,v,eps=fs('1.09 1.20 1.699 2.3 1.15 1.18 .00001')
assert (a,b,h,H,eps)==(ledger.a,ledger.b,ledger.H,ledger.limit,ledger.cheap)
D,alpha,lam,c,tau=fs('1.345 2.97e-10 4.12e-13 4.70e-13 1.39e-12')
assert (D,alpha,lam,c,tau)==(ledger.D,ledger.alpha,ledger.lam,ledger.c,ledger.tau)
assert F('.000025')-alpha-77*lam>2*eps
def classify(r):
    assert r>=F('.68286')
    if r<a or b<=r<=h:return 'blocked'
    if r<b:return 'near'
    if r<=H:return 'paid'
    if 3<r<F('5.54'):return 'outer'
    return 'unused'
e=F(1,10**30)
for x,expected in [(a,'blocked near near'),(b,'near blocked blocked'),(h,'blocked blocked paid'),(H,'paid paid unused'),(F(3),'unused unused outer'),(F('5.54'),'outer unused unused')]:
    assert [classify(x+i*e) for i in (-1,0,1)]==expected.split()
assert classify(F('.68286'))=='blocked'
assert F('.90')**2<a*a-b*b/4<b*b-a*a/4<F('1.07')**2
assert (b*b-a*a)/a<F('.232')<a
for delta in fs('0 .232'):
    assert b*b-a*a/4+F('.17')**2/2+delta**2-a*delta/2<a*a
assert 4*b*b-h*h<h*h
assert max((1-F(1,2*i)-F(1,2*j))*b*b for i in range(1,5) for j in range(1,6-i))==7*b*b/12<a*a
poles=[fs('0 0 .9'),fs('0 0 -.9')]
roots=[fs('.65 0 0'),fs('-.325 .56 0'),fs('-.325 -.56 0')]
pts=poles+roots
assert h*h<pair(*poles)<=H*H
for i in range(2,5):
    assert all(a*a<=pair(pts[i],pts[j])<b*b for j in range(i))
records={(i,j,k) for i in range(2,5) for j,k in ((0,1),(1,0))}
assert len(records)*tau/6==tau<len(records)*tau/5
print('GEOMETRY six records; negative control denominator 5 overdraws one chord')
assert H==2*u
for dy,status in ((-e,'paid'),(0,'paid'),(e,'unused')):
    assert a<=u+dy<b and classify(u+(u+dy))==status
assert not (u+u<H) # replacing <=H by <H would miss this paid occurrence
for x,ys in [(v,[b]*3),(v,[u,b]),(b,[b]*4),(b,[u,b,b]),(b,[u,u])]:
    k=len(ys)
    z=[(H*H-x*x-y*y)/(2*x) for y in ys]
    gap=comb(k,2)*a*a-k*sum(y*y for y in ys)+sum(z)**2
    assert min(z)>0 and gap>0
    print('LONG x,k,short-count,spread margin',x,k,ys.count(u),gap)
for i in range(5):
    for j in range(i+1):
        # i partners total, j short. 4 excluded; larger sets contain 4.
        if i<3 and not (i>=2 and j):assert i+j<=2
        if i<4 and not (i>=3 and j) and j<2:assert i+j<=3
assert (11+12,11*12)==(6+17,132)
R,J,U,rho=fs('3.27 4.27 5.27 .27')
p=R/(2*J); z=1-p
assert z==U/(2*J) and J*J-p*R*R-z*U*U==-3
def tent(r):return 1/max(J,r)-p/max(R,r)-z/max(U,r)
assert H<3==R-rho and U+rho==F('5.54')<13-7
assert tent(R)==tent(U)==0 and tent(J)==1/(2*J**2)
n=(2*pi2-F('4.681'))/tent(J)
assert 58<n<59
print('ANNULUS fractional count',n,'=> 59; depth floor',13-U-rho)
Dp,t,d,m=fs('1.635 .399 1.4 1.112')
Rp=Dp/2
assert 2*t<a<m<u<v<b<Rp+t<d<Dp<h and Rp-t<a
def cap(rad,y): return y*y*(rad-y/3)
def weight(r):
    x=(r*r+Rp*Rp-t*t)/(2*r)
    assert 0<Rp-x<2*Rp and 0<t-r+x<2*t
    w=(2*cap(Rp,Rp-r/2)+2*(cap(Rp,Rp-x)+cap(t,t-r+x)))/(Dp**3/6)
    assert w==ledger.w(r)
    return w
assert weight(a)>weight(m)>weight(u)>weight(v)>weight(b)>0
for x,l in [(u,2),(v,3)]:
    gap=17*(1-weight(x)/weight(m))-l
    assert gap>0
    print('LOSS margin',x,gap)
A=4+2*(t/Rp)**3; B=36/(pi2*Dp**3)
def short(q):return c*(q-6/(pi2*d**3))+tau*(17*(A*q-B)/weight(m)-132*q)/6+eps*(1-q)
assert 0<short(1)-short(0)+eps<eps
assert short(1)==ledger.short_payment()
print('SHORT q slope',short(1)-short(0))
kernel,_,nu=screen.build()
_,_,bill=geometry.check_geometry()
assert geometry.const==F('181.9636')
X=screen.s*(U+rho); y=F('1.37')*X
assert screen.beta==F('1.37') and 0<y<77
bound=sum(y**i/factorial(i) for i in range(76))+y**76/factorial(76)/(1-y/77)
eta=screen.s*nu/(2*screen.M*X*bound)
credits=(alpha*(1-6/(pi1*D**3))-lam*F('181.9636')/2,ceil(n)*eta/2,short(1))
for credit,lo in zip(credits,[26389357804736,8841080540572,13374150907286]):
    print('CREDIT E24',*bracket(credit))
    assert bracket(credit)==(lo,lo+1)
cost=[k+bill-sum(credits) for k in kernel]
lo,hi=bracket(cost[0])[0],bracket(cost[1])[1]
print('COST E24',lo,hi)
assert (lo,hi)==(1448053927419448491963051,1448053927419448491963052)
assert ceil(cost[1]*10**12)==1448053927420
print('R73_CREDITS_PASS')
