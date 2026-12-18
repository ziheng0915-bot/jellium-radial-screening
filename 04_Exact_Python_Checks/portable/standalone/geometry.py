"""Gates on every positive ordinary column; exact ordinary steps in scaled x.
See the accompanying analytic proof for the reductions to these rational tests.
The P5 angular premise is verified in p5.py; P5 itself uses physical r.
"""
from fractions import Fraction as Q
from collections import Counter,defaultdict
from pathlib import Path
from math import factorial
import json,sys
if sys.version_info<(3,10) or not __debug__:raise SystemExit("Python >=3.10 without -O")
BASE=Path(__file__).resolve().parent
if __name__=='__main__':sys.path.insert(0,str(BASE))
import geom_catalogue as C, geom_labels as G, geom_angles as A, geom_k13 as K
from screen import s,M
D=Q('.68269')
def read(n):return json.loads((BASE/'data'/('geom_'+n+'.json')).read_bytes())
P=read('prices')
J=tuple(map(Q,P['jumps']));fees=tuple(map(Q,P['costs']))
L=Q(P['mid']); const=Q(P['constant']); coef=P['coef']; offset=Q(P['offset'])
def p5(r):
    if r<J[-2]:return fees[sum(r>=z for z in J[:-2])]
    if r<=J[-1]:return coef*(r-L)**2-offset
    return Q(0)
def branch(r):
    """Right trace polynomial in x=sr, not the isolated point at b0."""
    if r<J[-2] or r>=J[-1]:return (Q(0) if r>=J[-1] else p5(r),Q(0),Q(0))
    return (coef*L*L-offset,-2*coef*L/s,coef/(s*s))
def p5_checks():
    assert J==tuple(map(Q,['.93','1','1.04','1.061','1.09','1.192']))
    assert fees==tuple(map(Q,['77','38','25','18','8.4']))
    assert 2*L==sum(J[-2:]) and coef==65*5
    assert const==182*Q('.9998') and offset==27*Q('.9998')-Q('13.1622')
    for i,(n,g) in enumerate(zip((12,12,10,10,10),map(Q,('5.48','2.14','1.40','1.02','.84')))):
        assert fees[i]>=n*g+(n*(n-1)//2*65*(J[-1]-L)**2 if i<4 else 0)
    for i,r in enumerate(J):
        assert p5(r)==(fees[i+1] if i<4 else Q('-12.987075'))
        assert p5(r-Q('1e-12'))==(fees[i] if i<5 else coef*(r-Q('1e-12')-L)**2-offset)
    assert p5(J[-1]+Q('1e-12'))==0
def cap(a,b,t,c,d):
    # Common azimuth cosine >= c. Lens endpoint reduction, Sec. 5.
    W=b*b-a*a; L0=a*a-t*t/4; H=b*b-t*t/4; Z=W/(2*t); T=H-t*Z-Z*Z
    assert 0<L0<=T<=H and 0<W<t*t
    V=((L0,Q(0)),(H,Q(0)),(T,Z))
    for j,(X,z) in enumerate(V):
        for Y,w in V[j:]:
            v=X+Y+(z+w)**2-d*d
            assert v<0 or v*v<4*c*c*X*Y
def wide(R):
    k11,k10=Q('.84125353283118'),Q('.80901699437494742410')
    assert k11<G.coslo(2*G.piH/11) and (4*k10-1)**2<5
    for a,b,T,c,k,m,g in R:
        W=b*b-a*a; L0=a*a-T*T/4; H=b*b-T*T/4
        assert 0<W<D*D and 0<L0<H and k11*k11*H<L0 and 1<T
        cap(a,b,D,k11,D);cap(a,b,Q('.92'),k10,D)
        x=1-g*g/(2*L0); z=Q('.801') if x>Q('.284') else Q('.795')
        assert x>2*z*z-1 and z<k10
        cap(a,b,Q(1),z,D);cap(a,b,Q(1),Q(1,2),T)
    assert all(36*n+24*e>=360 for n in range(3,12) for e in range(n+1) if n+e>=12)
def gates():
    R=C.R
    assert len(R)==len(set(R))==477 and K.R==R
    assert all(Q(j)==row[4] for row,(_,_,_,_,j,_,_) in zip(R,C.RR))
    # Recreate all tags and their two-sided chord tests. Do not assume a Boolean permission flag.
    G.check(R); wide(R)
    assert read('gates')=={'tight':True,'k13':list(range(66,71))}
    K.reverse()
    for i,t in K.U0.items():K.base(i);K.front(i,t)
    assert A.verify()==read('angle_variants')
    for a in read('angle_variants'):
        u=a['u']; z=A.ix[u]
        assert Q(z['u'])==Q(u,1000)>=Q('1.09') and Q(z['ell'])>=Q('1.095')
        assert Q(z['Y'])<=Q('1.78') and z['rates20']==[1,2,3,4,5,6,7,8,10,12,16,20]
        assert a['eligible']==[i for i,row in enumerate(R) if C.eligible40(u,row)]
def check_geometry():
    p5_checks(); gates()
    cols=C.enumerate_cols(); data=read('g0')
    I,W,u=data['idx'],data['weights'],data['u']
    assert all(type(x)==int and 0<=x<len(cols) for x in I)
    assert len(cols)==31025 and len(I)==len(set(I))==len(W)==702
    assert all(type(t)==int and t>=0 for t in W+[u])
    assert data['v']==data['short']==0 and Q(data['L'])==L and u>0
    raw=defaultdict(int); counts=Counter(); parents=Counter(); bill=const*u
    for addr,f in zip(I,W):
        i,key,args,extra=cols[addr]; a,b,T,c,k,m,g=C.RR[i]
        if f:
            assert key in ('columns','tight','angnew','k13'),(addr,key)
            if key=='angnew': assert C.eligible40(args[0],C.R[i]),addr
            if key=='k13':assert i in K.U0,addr
            if key in ('columns','tight'):
                j,U,tc,tg=args
                assert i==j
                key='plain' if U==0 else key+'-'+('c' if tc else '')+('g' if tg else '')
            counts[key]+=1; parents[k]+=1
        bill+=k*f
        for l,r,v in [(68269000,92000000,3200),(92000000,100000000,2880),
                      (100000000,T,1760),(T,c,400),(T,g,400),(a,b,-160),(a,m,-160),*extra]:
            assert 68269000<=l<=r<=178000000,(addr,l,r)
            raw[l]+=v*f;raw[r]-=v*f
    assert sum(raw.values())==0 and min(raw)==68269000
    assert counts==Counter({'plain':245,'columns-cg':43,'tight-cg':12,'columns-c':69,'tight-c':26,'columns-g':8,'tight-g':6,'angnew':15,'k13':1})
    assert parents==Counter({12:423,13:2})
    print('ACTIVE GEOMETRY PASS',dict(counts),'P5',u,'ordinary cost numerator',bill-const*u)
    return dict(raw),u,s*bill/(2*M)
if __name__=='__main__':check_geometry()
