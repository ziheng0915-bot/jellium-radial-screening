"""R41 exact catalogue arithmetic and charge proof gates. Python 3.10+, standard library."""
from fractions import Fraction as Q
from math import isqrt,factorial
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
import json,sys
if not __debug__:raise SystemExit('no -O')
d,h,h14=map(Q,['.68269','.542636486829','.563950300360'])
units=10**8
def e(x):
    y=x*units
    assert y==int(y)
    return int(y)
UU=list(map(Q,['1.0976','1.0978','1.098','1.0985','1.099','1.0995','1.100','1.1005','1.101','1.10159722','1.10125','1.1015','1.10159721']))
def floorroot(r,n=units):
    return isqrt(r.numerator*n*n//r.denominator)
def box(r):
    den=10**26
    i=floorroot(r,den)
    return Q(i,den),Q(i+1,den)
r5,R5=box(Q(5))
@lru_cache(None)
def lower(M,U):
    assert M>h*M and U*U<2*(1-h)*M*M
    S=U**2-(1-h*h)*M*M
    assert S>0
    l,r=box(S);l+=h*M;r+=h*M
    assert h*M<Q('1.075')<l<=r<M
    z=(M*M-r*r)/(2*U);Z=(M*M-l*l)/(2*U)
    assert 0<z<=Z<U/2
    L=M*M-(U/2+Z)**2;H=M*M-(U/2+z)**2
    T=floorroot(L*(5-R5)/2)
    assert T==floorroot(H*(5-r5)/2)
    W=Q(T,units)**2*2/(5-R5)
    q=W+Z*Z-U*U/4
    assert q>0 and (1-h*h)*q*q<=h*h*U*U*W
    W=Q(T+1,units)**2*2/(5-r5)
    q=W+z*z-U*U/4
    assert q>0 and (1-h*h)*q*q>h*h*U*U*W
    return T,l
@lru_cache(None)
def upper(M,U,A):
    H=M*M-U*U/4
    x=1-A*A/(2*H)
    assert Q('.31')<x<Q('.5')
    y2=16*H*x*x*(1-x*x)
    Y=floorroot(y2)
    if Q(Y,units)**2<y2:Y+=1
    assert Q(Y-1,units)**2<y2<=Q(Y,units)**2
    return Y
def labels(R):
    for i,(a,b,A,c,k,m,g) in enumerate(R):
        if k!=12:continue
        assert a>=Q('1.075') and Q('1.055')<=A<UU[0]
        for label,M,t in [('c',m,c),('g',b,g)]:
            wide=label=='g' and i>=437
            if wide:
                assert M<=Q('1.190') and t<=Q('1.129')
                Y0=176000000
            else:
                assert M<=Q('1.173') and t<=Q('1.122')
                Y0=172000000 if A>=Q('1.08')else 175000000 if A>=Q('1.07')else 178000000
            for U in UU:
                if U>=t:continue
                T,l=lower(M,U)
                Y=min(Y0,upper(M,U,A))
                assert l>=Q('1.099' if wide else '1.120')
                assert T>=(117670000 if wide else 118200000)
                yield i,label,e(U),T,Y
def catalogue(R):
    tags=list(labels(R))
    lines=sorted(','.join(map(str,r))+'\n' for r in tags)
    raw=''.join(lines).encode('ascii')
    digest=sha256(raw).hexdigest()
    print('labels',len(tags),'SHA256',digest)
    assert len(tags)==10624 and digest=='07cbf6c98a5f1534bad02382b3c7e9fc85b212352ca58911c9fdb8ecbaadf909'
    return raw,tags

def atan(t,n):
    return sum(Q((-1)**i,(2*i+1)*t**(2*i+1)) for i in range(n+1))
piL=16*atan(5,13)-4*atan(239,12)
piH=16*atan(5,12)-4*atan(239,13)
assert Q('3.14159')<piL<piH<Q('3.141593')
@lru_cache(None)
def coslo(x):
    assert 0<x<3
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(10))
def proj(l,M,p,q):
    W=M*M-l*l;L=l*l-q*q/4;H=M*M-p*p/4
    assert 0<L<H and 0<W<2*p*p
    return L,H,W/(4*L)+W/(p*p),W/(2*p)
def oldstar(R):
    def corner(I,J,t,o):
        assert all(x*x+y*y-t*t<2*x*y*o for x in I for y in J)
    for a,b,A,c,k,m,g in R:
        assert d<A<a<m<=b and A<c<=g<b
        if m==b:
            assert c==g and k in (12,13)
            corner((a,b),(a,b),c,h if k==12 else h14)
        else:
            assert k==12
            corner((a,m),(a,m),c,h)
            corner((a,m),(m,b),g,h)
            corner((m,b),(m,b),g,h14)
        W=b*b-a*a
        L,H,_,_=proj(a,b,A,g)
        assert (W/A)**2+W**2/(4*L)+H<A*A
        for p,n in [(d,12),(Q('.9'),11)]:
            L,H,_,_=proj(a,b,p,A)
            V=(W/p)**2+W**2/(4*L)
            x=1-g*g/(2*L);y=1-(A*A-V)/(2*H);z=1-(d*d-V)/(2*H)
            assert -1<x<y<z<coslo(2*piH/n)
            assert (1-x*x)*(1-y*y)>(z-x*y)**2
    assert all(2*i+j<=24 for i in range(14) for j in range(14-i) if i+(j>0)<=12)
    # All inner/outer costs with two independently tagged accounts.
    for C in (0,1):
        for G in (0,1):
            for danger in (0,1):
                # C and G indicate discounted length bands, active or not.
                mark_inner=danger or (not C and not G)
                mark_outer=danger or not G
                pay_c=not C or danger
                pay_g=not G or danger
                assert 2*mark_inner<=pay_c+pay_g and mark_outer<=pay_g
                assert not danger or (mark_inner and mark_outer)
    print('old star, short ledger, BOTH local score PASS')
def forward(R,tags):
    U=UU[0]
    L,H,eps,_=proj(Q('1.099'),Q('1.19'),U,Q('1.129'))
    assert eps<Q('.5')
    groups=[tuple(map(Q,z))for z in [('1.1773','1.07475','1.0841'),('1.186','1.080','1.0787'),('1.190','1.085','1.0791')]]
    for M,A,gamma in groups:
        H=M*M-U*U/4
        assert 0<gamma<2*piL/5 and 6*gamma>2*piH
        assert coslo(gamma)>1-A*A/(2*H)
        top=2*piH-4*gamma
        assert top<piL and 2*H*(1-coslo(top))<Q('1.76')**2
    for r in R[437:]:
        assert any(r[1]<=M and r[2]>=A for M,A,g in groups)
    for wide in (False,True):
        z=[(T,Y)for i,s,u,T,Y in tags if (i>=437 and s=='g')==wide]
        print('wide',wide,'count',len(z),'min T8',min(t for t,y in z),'max Y8',max(y for t,y in z))
    # Every new upper limit strictly tighter than old tier; no coincidences.
    for i,s,u,T,Y in tags:
        a,b,A,c,k,m,g=R[i]
        M=m if s=='c' else b
        H=M*M-Q(u,units)**2/4
        x=1-A*A/(2*H)
        Y0=176000000 if s=='g' and i>=437 else 172000000 if A>=Q('1.08')else 175000000 if A>=Q('1.07')else 178000000
        assert x>(R5-1)/4 and x<Q('.5') and Y<Y0
        assert Q(Y-1,units)**2<16*H*x*x*(1-x*x)<=Q(Y,units)**2
def xlower(L,Z,M,l,q,U,o):
    C=2*Z*Z+q*q/2+o*(M-l)**2/(1-o)
    B=U*U/(1-o)-C
    return 1-U*U/B if B>U*U else (B-U*U)/(2*L)
def reverse(M,wide):
    l=Q('1.099' if wide else '1.120')
    ends=([Q('1.1767')]+[Q(i,1000)for i in range(1177,1761)])if wide else [Q(i,1000)for i in range(1182,1781)]
    ga,gb=(Q('.6745'),Q('1.122')) if wide else (38*piH/180,65*piH/180)
    assert 5*gb+ga>2*piH and 6*Q('1.11')>2*piH
    cut1,cut2=(Q('1.31'),Q('1.48')) if wide else (Q('1.32'),Q('1.45'))
    U=UU[0];margins=[]
    for p,q in zip(ends,ends[1:]):
        L,H,eps,Z=proj(l,M,p,q)
        z=1-d*d/(2*H);y=1-U*U/(2*H)
        x=xlower(L,Z,M,l,q,U,h)
        assert eps<1-z and 0<z<1 and y<coslo(Q('1.11')) and x>2*z*z-1
        if not wide or p>=Q('1.19') or M<=Q('1.1875'):
            assert z<coslo(ga) and y<coslo(gb)
        if q<=cut1:assert x>(R5-1)/4
        if p>=cut2:assert y<(r5-1)/4
        margins.append(min(1-z-eps,x-2*z*z+1))
    print('reverse M',M,'slabs',len(margins),'min absorption/skip slack floor E10',int(min(margins)*10**10))
def caps(tags,R):
    for label,wide in [('c',False),('g',False),('g',True)]:
        data=[r for r in tags if r[1]==label and (r[0]>=437 and label=='g')==wide]
        ys=[r[4] for r in data]
        ts=[r[3] for r in data]
        assert max(ts)<(119000000 if wide else 132000000)
        assert min(ys)>(148000000 if wide else 145000000)
        print('label, wide, count, T8 bounds, Y8 bounds',label,wide,len(data),min(ts),max(ts),min(ys),max(ys))

def check(R):
    raw,tags=catalogue(R)
    assert raw==(Path(__file__).resolve().parent/'data/geom_tags.csv').read_bytes()
    oldstar(R)
    forward(R,tags)
    for M,wide in [('1.19',True),('1.1875',True),('1.173',False)]: reverse(Q(M),wide)
    caps(tags,R)
