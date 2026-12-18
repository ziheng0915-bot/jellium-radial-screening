"""R73 SA3. python -I -S -B tests/certificate.py /path/to/standalone"""
import sys
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
from math import comb
if not __debug__ or sys.version_info < (3,10): raise SystemExit("Python >=3.10 without -O")
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import geometry as G, p5, screen
s=Q('.999824805135299337')
M=1000000006559249877727211
assert (s,M)==(G.s,G.M)
# Independently generate Legendre series by recurrence, not Rodrigues.
w=[9998,27095,35340,31400,18693,5997,0,0,1324,1311,454,0,0,0,0,10]
L=[[Q(1)],[Q(0),Q(1)]]
for j in range(1,15):
    A=[Q(0)]+L[-1]
    B=L[-2]+[Q(0)]*2
    L.append([((2*j+1)*x-j*y)/(j+1) for x,y in zip(A,B,strict=True)])
F=[sum(t*v[i] for t,v in zip(w,L) if i<len(v))/10000 for i in range(16)]
assert sum(F)==Q('13.1622') and min(w)>=0 and w[0]==9998
h=Q(1,2)
slope=sum(j*v*h**(j-1) for j,v in enumerate(F))
assert screen.ev(F,h)<0 and slope>0
def bound(lo,hi,cap):
    # Direct conversion on fixed equal subdivisions, closed coefficients.
    f=[(cap[i] if i<len(cap) else 0)-v for i,v in enumerate(F)]
    d=(hi-lo)/32
    for k in range(32):
        x=lo+k*d
        a=[sum(f[i]*comb(i,j)*x**(i-j) for i in range(j,16))*d**j/comb(15,j) for j in range(16)]
        assert all(sum(comb(i,j)*a[j] for j in range(i+1))>=0 for i in range(16))
a,b,m=map(Q,('1.09','1.192','1.141'))
bound(Q(-1),h,[])
bound(1-b*b/(2*a*a),1-a*a/(2*b*b),[27*h*h-slope*h,slope-27,27])
cuts=list(map(Q,('.93','1','1.04','1.061','1.09','1.192')))
fees=list(map(Q,('77','38','25','18','8.4')))
for t,cap,n,p in zip([Q('.68')]+cuts[:4],map(Q,('5.48','2.14','1.40','1.02','.84')),[12,12,10,10,10],fees,strict=True):
    bound(h,1-t*t/(2*b*b),[cap])
    assert n*cap+(t<cuts[3])*comb(n,2)*65*(b-m)**2<=p
assert p5.check_p5()['slope']==slope
print('Fang(1/2)',screen.ev(F,h),'slope',slope,'closed Bernstein cells',7*32)
raw,u,bill=G.check_geometry()
I=G.read('g0')
assert u==169235694070419296 and len(set(I['idx']))==702
cols=G.C.enumerate_cols()
begin,end=Counter(),Counter()
def band(x,y,v):
    assert x<=y
    begin[x]+=v*f
    end[y]+=v*f
n=Counter()
for j,f in zip(I['idx'],I['weights'],strict=True):
    if not f:continue
    i,key,args,ex=cols[j]
    l,r,A,c,k,m1,g=G.C.R[i]
    n[k]+=f
    z=[Q('.68269'),Q('.92'),Q(1),A]
    for x,y,v in zip(z,z[1:],[10,9,Q(11,2)]):band(x,y,v)
    for y in [c,g]:band(A,y,Q(5,4))
    for y in [r,m1]:band(l,y,-h)
    if key=='k13':assert c==g and m1==r
    for x,y,rate in ex:
        assert rate in ({-160,640,800} if key=='k13' else
                        {-80,*[36*t for t in (1,2,3,4,5,6,7,8,10,12,16,20)]} if key=='angnew' else {-80,320,400})
        band(Q(x,10**8),Q(y,10**8),Q(rate,320))
assert sum(t>0 for t in I['weights'])==425
cost=sum(k*t for k,t in n.items())
assert cost==925890546976162116964
assert 2*M*bill==s*(cost+Q('181.9636')*u)
print('parent sums',sorted(n.items()),'half bill',bill)
X=set(begin)|set(end)|{Q(k,10**8) for k in raw}
assert X.isdisjoint({s*t for t in cuts})
X=sorted(X|{s*t for t in cuts}|{s*Q('.68286'),s*Q('2.3')})
def physical(t,left):
    for d,v in zip(cuts,fees):
        if t<d or (left and t==d):return v
    if t<b or (left and t==b):return 325*(t-m)**2-Q('13.8324')
    return Q(0)
q=g=0
for x,y in zip(X,X[1:]):
    assert q==g # ordinary left trace
    q-=end[x]
    q+=begin[x]
    g+=Q(raw.get(10**8*x,0),320)
    assert q==g # ordinary actual point and right trace
    t=x/s
    p=G.branch(t)
    assert len(p)==3
    for z,left in [(x,False),((x+y)/2,False),(y,True)]:
        assert screen.ev(p,z)==physical(z/s,left)
    assert G.p5(t)==physical(t,t==b)<=screen.ev(p,x)
    if t in cuts:print('r, left, point, right',t,physical(t,True),G.p5(t),physical(t,False))
assert g==q==0
print('merged §5 cells incl. core and unpaid extension',len(X)-1)
# No file alteration. Inject an isolated positive spike at b0; both traces remain unchanged.
original=G.p5
try:
    G.p5=lambda t: Q(1) if t==b else original(t)
    assert screen.ev(G.branch(b),s*b)==0<G.p5(b)
    try:G.p5_checks()
    except AssertionError as e:
        import traceback
        hit=traceback.extract_tb(e.__traceback__)[-1]
        assert hit.name=='p5_checks' and 'p5(r)==' in hit.line
        print('REJECT isolated spike at 149/125:',hit.name,hit.lineno,hit.line)
    else:raise AssertionError('undetected spike')
finally:G.p5=original
G.p5_checks()
print('R73_CERTIFICATE_PASS')
