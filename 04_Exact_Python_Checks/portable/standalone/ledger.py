"""Compact independent certificate: arithmetic of the spatial payments.
All energies: rho=1, 1/r. x=s*r only inside the screen and ordinary steps.
No archive inputs, no certified endpoints as premises, no optional field rebates.
"""
from fractions import Fraction as Q
from math import ceil, floor, comb, factorial as fac
from pathlib import Path
import sys
if not __debug__ or sys.version_info<(3,10):raise SystemExit('Python >=3.10, no -O')
if __name__=='__main__':sys.path.insert(0,str(Path(__file__).resolve().parent))
import geometry as G, screen as F
from screen import s,M,beta
D,alpha,lam,pi60=map(Q,('1.345','2.97e-10','4.12e-13','3.141592653589793238462643383279'))
d,c,pl,tau,cheap=map(Q,('1.4','4.70e-13','3.141592653589793','1.39e-12','1e-5'))
a,b,H,limit,m=map(Q,('1.09','1.20','1.699','2.3','1.112'))
J,t=map(Q,('1.635','.399')); R=J/2
def atan(q,n):return sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
def lens(r,z):return max(Q(0),1-r/z)**2*(1+r/(2*z))
def w(r):
    assert R-t<r<J
    return lens(r,J)+max(Q(0),R+t-r)**2*(r*r+2*r*(R+t)-3*(R-t)**2)/(r*J**3)
def short_payment():
    # Near neighbors in a lens: radial difference and axial gap squared are
    # <= eps*(2Y-rho1^2-rho2^2); any azimuth gap <= pi/3 forces distance < a.
    W=b*b-a*a; X=a*a-b*b/4; Y=b*b-a*a/4
    assert 0<W<a*a and X>0 and W/(4*X)+W/(a*a)<Q(1,2) and Y<a*a
    # Midpoint ball gives clique; Radon decomposition excludes four centers.
    assert 4*b*b-H*H<H*H
    assert max(1-Q(1,2*i)-Q(1,2*j) for i in range(1,5) for j in range(1,6-i))*b*b<a*a
    share=Q(1,2*3)
    assert 6*share==1
    u,v=map(Q,('1.15','1.18')); assert a<m<u<v<b<d<J<H<limit and limit==2*u
    for x,ys in [(v,[b]*3),(v,[u,b]),(b,[b]*4),(b,[u,b,b]),(b,[u,u])]:
        n=len(ys)
        Z=[(limit**2-x*x-y*y)/(2*x) for y in ys]
        assert min(Z)>0 and n*sum(y*y for y in ys)-sum(Z)**2<comb(n,2)*a*a
    # Loss 0,2,3; combine d_i^2-6d_i >= 17 d_i -132.
    assert 11+12==17+6 and 11*12==132
    assert 2*t<a and R-t<a<b<R+t<J
    assert w(m)>0 and 17*(1-w(u)/w(m))>2 and 17*(1-w(v)/w(m))>3
    # binom(n,2)-(2n-3)=(n-2)(n-3)/2 and binom(n,2)-(n-1)=(n-1)(n-2)/2.
    # Disjoint inner balls, ordered w=L_J+2 C_t on near, X_w >= Aq-B.
    A=4+2*(t/R)**3; B=36/(pl*J**3)
    assert 0<c+tau*share*(17*A/w(m)-132)<cheap
    return c*(1-6/(pl*d**3))+tau*share*(17*(A-B)/w(m)-132)
def matrices(P,slow):
    # Multiply spatial inequality by M*x*exp(33x)/s, scale R0, retain
    # a positive physical transfer polynomial, as well as the base kernel.
    R0=F.R
    N=[z+floor(R0*slow*(33-beta)**i/fac(i)) for i,z in enumerate(P)]+[0,0]
    ml,_=F.laplace(F.moments(),20,0,Q(1),25)
    AP=[]
    for i in range(26):
        y=F.t[i-1] if i else Q(0)
        for j in range(max(i-1,0),25):
            z=F.t[j]*comb(j+1,i)
            y-=z*Q(ml[j+1-i]+(2 if z>=0 else -1),F.S)
        AP.append(y)
    x=Q('.68')
    assert F.ray([sum(z*comb(j,i)*x**(j-i) for j,z in enumerate(AP) if j>=i) for i in range(26)],2)
    assert 33*s>20
    EE=F.times([z*M/s**i for i,z in enumerate(AP)],[(33-20/s)**i/fac(i) for i in range(65)])
    for i,z in enumerate(EE):N[i]+=floor(R0*z)
    assert 33*limit*s<76<144
    lo=[0]+[R0*33**i//fac(i) for i in range(144)]
    hi=[0]+[ceil(Q(R0*33**i,fac(i))) for i in range(144)]
    hi[-1]=ceil(Q(R0*33**143,fac(143))/(1-Q(76,144)))
    assert len(N)==147 and len(lo)==len(hi)==145
    return N,lo,hi
def scan(P,slow,raw,u,core):
    N,lo,hi=matrices(P,slow)
    assert s*Q('.68')<G.D<s*core and core==Q('.68286')
    splits={core,*G.J,b,D,H,limit,m,*[Q(i,1000) for i in (1093,1097,1102,1106,1111,1140,1180,1870,1880)]}
    assert all(s*r*10**8 not in raw for r in splits)
    X=sorted({s*r for r in splits}|{Q(k,10**8) for k in raw})
    assert X[0]==G.D and X[-1]==s*limit and max(raw)<2*10**8
    assert a==G.J[-2] and G.J[-1]<b<D
    g=leaves=0
    for x,y in zip(X,X[1:]):
        g+=raw.get(x*10**8,0)
        r=x/s
        p=G.branch(r)
        assert F.ev(p,x)>=G.p5(r) and F.ev(p,(x+y)/2)==G.p5((x+y)/(2*s))
        # Physical endpoints .68286 and 1.20 are included in the forbidden rows;
        # 1.699 uses the closed left trace; 2.3 is included in the last slab.
        if r<a or b<=r<H:
            price=Q('.00005') if r<a else Q('.000025')
            assert (price-alpha-max(G.fees)*lam)/2>cheap
            extra=Q(0)  # gross S already dominates old lens + signed price + 2*cheap
        elif a<=r<b:
            price=alpha*lens(r,D)+c*lens(r,d)+17*tau/3*max(0,w(r)/w(m)-1)
            extra=lam
        else:
            assert H<=r<limit and r>D and G.p5(r)==0
            price=tau; extra=Q(0)
        q=[z*(u+extra*M/s) for z in p]
        q[0]+=Q(g,320)+price*M/s
        assert q[2]>=0
        # When a slab straddles zero, test both exponential envelopes on
        # the entire slab. No sign decision is based on a mesh.
        vmax=max(F.ev(q,x),F.ev(q,y)); vmin=min(F.ev(q,x),F.ev(q,y))
        if q[2] and x<=s*G.L<=y:vmin=min(vmin,F.ev(q,s*G.L))
        for E in ([lo] if vmax<=0 else [hi] if vmin>=0 else [lo,hi]):
            cost=F.times(q,E)
            assert len(cost)==len(N)
            p0=[z-ceil(t0) for z,t0 in zip(N,cost)]
            try:leaves+=F.cover(F.shift_down(p0,x),y-x)
            except AssertionError:raise AssertionError(('unclosed slab',x,y,r,g,price)) from None
    assert g==0 and X[-1]>2
    print('PAID slabs/leaves',len(X)-1,leaves,'through r=',limit,flush=True)
    # Overlap begins at scaled x=2 (before physical 2.3). No price beyond 2.3.
    for j in range(2,24):
        p=F.shift_down(P,Q(j))
        z=F.R*slow*F.expdown((33-beta)*j)
        for i in range(len(p)):
            p[i]+=floor(z);z=z*(33-beta)/(i+1)
        if min(p)>=0:
            print('UNPAID analytic tail x >=',j,flush=True);return
        F.cover(p,Q(1))
    raise AssertionError('unclosed spatial tail')
def annulus(P,slow):
    # Smooth Newton tent with sphere radius .27. At depth 13 all neighbors
    # below 5.54 are themselves depth >=7. Positive residual is not stacked
    # with another exterior credit. The smoothed cap is proved in Sec. 4.
    h=Q(1); center=Q('4.27'); radius=Q('.27')
    lower=center-h-radius; upper=center+h+radius
    assert lower>limit and 13>7+upper and 13>3+center+h and s*lower>2
    lo,hi=s*lower,s*upper
    leaves=slabs=0
    while lo<hi:
        end=min(hi,lo+Q(1,8))
        p=F.shift_down(P,lo)
        z=F.R*slow*F.expdown((33-beta)*lo)/2
        for i in range(len(p)):
            p[i]+=floor(z);z=z*(33-beta)/(i+1)
        leaves+=F.cover(p,end-lo);slabs+=1
        lo=end
    x=beta*hi;assert 0<x<77
    cap=sum(x**i/fac(i) for i in range(76))+x**76/fac(76)/(1-x/77)
    eta=s*slow/(2*M*hi*cap)
    pi=16*atan(5,28)-4*atan(239,29)
    count=ceil((2*pi*h*h-Q('4.681'))/(h/(2*center**2)))
    assert count==59 and eta>0
    print('ANNULUS slabs/leaves',slabs,leaves,'ordered count',count,'eta E24',*F.e24([eta,eta]))
    return count*eta/2
def total(C0,payments,tick=None):
    assert tuple(k for k,v in payments)==('R60','outer','short'), 'missing or double payment'
    assert all(isinstance(x,Q) and x>0 for k,x in payments)
    C=tuple(z-sum(x for k,x in payments) for z in C0)
    if tick is None:tick=ceil(C[1]*10**12)
    assert Q(tick-1,10**12)<C[0]<=C[1]<=Q(tick,10**12),'invalid upward tick'
    return C,tick
def check_ledger(kernel,core):
    (lo,hi),P,slow=kernel
    assert 3<pl<pi60<16*atan(5,32)-4*atan(239,33)
    assert 0<slow/M<Q('1e-8') and lo<=hi
    raw,u,bill=G.check_geometry()
    C0=(lo+bill,hi+bill)
    print('C0 E24',*F.e24(C0),flush=True)
    scan(P,slow,raw,u,core)
    payments=(('R60',alpha*(1-6/(pi60*D**3))-lam*G.const/2),
              ('outer',annulus(P,slow)),('short',short_payment()))
    C,tick=total(C0,payments)
    for k,x in payments:print(k,'E24',*F.e24([x,x]),'exact',x)
    print('COMPACT E24',*F.e24(C),'tick',tick,flush=True)
    return dict(C0=C0,C=C,tick=tick,**dict(payments))
if __name__=='__main__':
    from stability import check_stability
    check_ledger(F.build(),check_stability()['bulk_core'])
