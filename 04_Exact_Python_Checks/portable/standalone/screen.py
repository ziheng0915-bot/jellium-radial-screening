"""Exact screening verifier. Units: physical r, scaled x=s*r, X=(K/s)^2.
Fourier kernel exp(-i K·r); all intervals and comparisons are rational.
No embedded energy endpoint.  Call build() then radial(P,vp,slabs).
"""
import json,sys
from fractions import Fraction as F
from math import factorial as fac,comb,lcm,ceil
from pathlib import Path
from collections import defaultdict
if not __debug__ or sys.version_info < (3,10):raise SystemExit("Python 3.10+ without -O required")
def get(key):return json.loads((Path(__file__).resolve().parent/'data'/('screen_'+key+'.json')).read_bytes())
j47=get('core');w51=get('gram');w25=get('transfer')
assert tuple(map(F,w51['R']))==tuple(map(F,['.001','.1','.2','.25']))
assert all(isinstance(x,int) for x in j47['c']+w25['q'])
s=F(j47['s']);c=j47['c'];[(beta,v)]=j47['poles'];beta=F(beta);M=sum(c)+v
assert (s,beta,M,len(c),j47['alpha'])==(F('.999824805135299337'),F('1.37'),1000000006559249877727211,145,33)
assert s*F('.683')>s*F('.68286')>F('.68269') and F('.68269')/s>F('.68')
[mod]=j47['mod'];l,f,bias,w=map(F,mod);assert (l,f,bias)==(14,10,F(1,4)) and w>0
h=j47['h658'];assert h>0
b=w25['b'];q=[F(x,w25['scale']) for x in w25['q']];assert (b,len(q),w25['n'])==(20,25,24)
t=[sum(u*comb(i,j) for i,u in enumerate(q) if i>=j)*(-2*b)**j/fac(j+1) for j in range(len(q))]
d=[(-66)**i*sum(c[j]*comb(j,i) for j in range(i,145)) for i in range(145)]
def plus(p,q,a=1):
    z=p.copy()+[0]*max(0,len(q)-len(p))
    for i,u in enumerate(q):z[i]+=a*u
    return z
def times(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        if u:
            for j,vv in enumerate(q):out[i+j]+=u*vv
    return out
def power(a,n):return [comb(n,i)*a**(n-i) for i in range(n+1)]
def ev(p,x):
    z=0
    for u in reversed(p):z=z*x+u
    return z
def trim(p):
    while len(p)>1 and not p[-1]:p.pop()
    return p
def split(p,n=70):
    if min(p)>=0:return 1
    assert n and min(p[0],p[-1])>=0,('negative or unresolved',n)
    a=[];b=[]
    while p:
        a.append(p[0]<<(len(p)-1));b.append(p[-1]<<(len(p)-1))
        p=[u+v for u,v in zip(p,p[1:])]
    return split(a,n-1)+split(b[::-1],n-1)
def ray(p,scale):
    D=lcm(*(v.denominator for v in p));n=len(p)-1
    return split([int(D*y)*scale**i*fac(i)*fac(n-i) for i,y in enumerate(p)])
def spec():
    # Work directly in the ordinary monomial basis of the original screened r*q.
    N=[];D=[1]
    for j,a in enumerate(d):
        H=[a*(-1)**i*comb(j+1,2*i+1)*33**(j-2*i) for i in range(j//2+1)]
        N=plus(times([1089,1],N),H);D=times([1089,1],D)
    N=plus(times(N,[beta**2,1]),D,v);D=times(D,[beta**2,1])
    for W,U in [([h*8*658**3],power(658**2,3)),([M*w*bias*8*14**3],power(196,3)),
                ([M*w*8*14**3*296,M*w*8*14**3],times([296**2,192,1],[296**2,192,1]))]:
        N=plus(times(N,U),times(D,W));D=times(D,U)
    integral_half_over_pi=2*F(N[0],M*D[0])/s**2
    assert integral_half_over_pi>0
    A=trim(plus([M*z for z in D],[0]+N,-1))
    assert len(A)==156 and A[0]==M*D[0]
    # Recurrence for (K²+b²)^i U_i; common denominator (K²+b²)^26.
    past=[0];cur=[1];W=[]
    for i,z in enumerate(q):
        W=plus(W,times(cur,power(b*b,24-i)),2*b*z)
        past,cur=cur,plus(times([-2*b*b,2],cur),times(power(b*b,2),past),-1)
    U=power(b*b,26)
    assert W[0]/U[0]==sum(y*fac(i+2)/b**(i+3) for i,y in enumerate(t))
    def scaled(p):return [y*s**(2*i) for i,y in enumerate(p)]
    base=times(A,scaled(U));change=[0]+times(D,scaled(W))
    G=trim(plus(base,change,-M*s*s))
    assert G[0]==M*D[0]*U[0] and G[-1]>0
    count=ray(G,512)
    print('SCREEN spectrum X degree/leaves',len(G)-1,count,flush=True)
    controls=[F('7.173727184'),F('11.746999221')]
    bad=plus(base,change,-2*M*s*s)
    fail=[k for k in controls if ev(bad,(k/s)**2)<0]
    assert fail
    print('REJECT double transfer at K =',*fail,flush=True)
    signs=[i for i in range(101) if ev(W,i*i)<0]
    positive=[i for i in range(101) if ev(W,i*i)>0]
    assert positive
    print('w spectrum, positive integer sample',positive[0], 'negative integer sample',signs[:1],flush=True)
    return integral_half_over_pi
def shell(a,b):
    return {a:F(-a**3,b**3-a**3),b:F(b**3,b**3-a**3)}
def rows():
    # Use integer milliradii, and cofactors instead of Gaussian elimination.
    p=[{r:F(1),175:F(-1)} for r in (1,100,200,250)]
    for a,b,d,e in [(260,280,300,320),(180,220,280,300)]:
        p.append({**shell(a,b),**{x:-y for x,y in shell(d,e).items()}})
    assert all(sum(vv.values())==0 for vv in p)
    def det(U):
        if not U:return F(1)
        return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in U[1:]]) for j,x in enumerate(U[0]))
    def vec(n):
        m=[[sum(z*r**(2*j) for r,z in row.items()) for row in p[:n]] for j in range(1,n)]
        u=[(-1)**i*det([r[:i]+r[i+1:] for r in m]) for i in range(n)]
        assert u[-1] and all(sum(z*x for z,x in zip(r,u))==0 for r in m)
        return [x/sum(map(abs,u)) for x in u]+[F(0)]*(6-n)
    terms=[(F(z),list(map(F,t))+[F(0)]*2) for z,t in w51['terms']]+[(F('.9'),vec(5)),(F('.1'),vec(6))]
    assert all(z>0 and len(u)==6 for z,u in terms)
    I=range(6);XX=[[sum(z*u[i]*u[j] for z,u in terms) for j in I] for i in I]
    assert sum(abs(x) for row in XX for x in row)<=F('2.4') and F('2.4')*F(5,8)**2<1
    BB=defaultdict(F)
    for i in I:
        for j in I:
            for a,x in p[i].items():
                for b,y in p[j].items():BB[a,b]+=x*y*XX[i][j]/4
    assert max(a+b for a,b in BB)==640 and sum(map(abs,BB.values()))<4
    assert all(BB[y,x]==BB[x,y] for x,y in BB)
    assert all(sum(z for (i,j),z in BB.items() if i==a)==0 for a,_ in BB)
    return BB
def moments():
    # Integrate the angular average over the signed rectangle [-a,a] x [-b,b].
    U=defaultdict(F);V=defaultdict(F)
    for (a,b),z in rows().items():
        z*=F(9,2*a**3*b**3)
        for x,sg in [(a+b,1),(abs(a-b),-1)]:
            U[x]+=z*a*b*x**4;V[x]-=sg*z*x**6
    den=lcm(*(z.denominator for z in [*U.values(),*V.values()]))
    tbl=[(x,int(U[x]*den),int(V[x]*den)) for x in U]
    def moment(n):
        return F(sum(x**n*(u*(n+6)+v) for x,u,v in tbl),
                 den*1000**n*(n+2)*(n+3)*(n+4)*(n+6))
    mm=[moment(i) for i in range(501)]
    assert mm[0]==mm[2]==0 and mm[4]>0
    return mm
S=10**178
def laplace(mm,z,im,scale,k,project=True):
    # Complex Laplace derivatives, error in each component < 1/S before rounding.
    J=340;assert J+k<len(mm);xx=F('.64')*(z+abs(im))*scale
    assert 0<=xx<J+2
    assert 4*xx**(J+1)/fac(J+1)/(1-xx/(J+2))<F(1,S)
    a=[(y/(i+1) if i%2==0 else F(0)) if project else y for i,y in enumerate(mm[:J+k+1])]
    den=lcm(*(u.denominator for u in a));m=[int(y*den) for y in a]
    D=lcm((z*scale).denominator,(im*scale).denominator)
    u,vv=int(-z*scale*D),int(im*scale*D)
    re,ii=1,0;A=[];B=[]
    for i in range(J+1):
        f=D**(J-i)*(fac(J)//fac(i));A.append(re*f);B.append(ii*f)
        re,ii=re*u-ii*vv,ii*u+re*vv
    def arr(c):
        return [sum(x*y for x,y in zip(c,m[i:]))*S*scale.numerator**i//
                (den*fac(J)*D**J*scale.denominator**i) for i in range(k+1)]
    return arr(A),arr(B) if im else None
def slift(mm):
    M0,_=laplace(mm,b,0,F(1),24,False)
    M1,_=laplace(mm,b,0,F(1),25)
    poly=[]
    for i in range(26):
        y=t[i-1] if i else F(0)
        for j in range(max(i-1,0),25):
            a=t[j]*comb(j+1,i)
            y-=a*F(M1[j+1-i]+(2 if a>=0 else -1),S)
        poly.append(y)
    x=F('.68')
    tr=[sum(z*comb(j,i)*x**(j-i) for j,z in enumerate(poly) if j>=i) for i in range(26)]
    print('SCREEN A(r)>=0 r>=.68, degree/leaves',len(tr)-1,ray(tr,2),flush=True)
    a=sum(z*F(f,S) for z,f in zip(t,M0));err=2*sum(map(abs,t))/S
    volume=4*sum(z*fac(i+2)/b**(i+3) for i,z in enumerate(t))
    def atan(u):
        y=sum(F((-1)**j,(2*j+1)*u**(2*j+1)) for j in range(70))
        return y,y+F(1,141*u**141)
    l,h=atan(5);u,vv=atan(239)
    lo,hi=sorted((x*volume-t[0]+a)/2 for x in (16*l-4*vv,16*h-4*u))
    return lo-err/2,hi+err/2
# Independent lower envelope from pair moments, *not* combined/data/lower.json.
R=10**100
def expdown(x):
    assert x>=0
    z=R;y=z
    for j in range(1,600):
        z=z*x.numerator//(j*x.denominator);y+=z
        if not z:break
    return F(y,R)
def envelope(mm):
    x=F('.68269');u=x-s*F('.64')
    assert u>0 and (658-beta)*u>2
    reserve=4*h*u*(1+658*u)/expdown(658*u-beta*x)
    assert reserve/M<F('1e-16')
    a,_=laplace(mm,F(14),0,s,2)
    m,n=laplace(mm,F(14),10,s,1)
    J,H,G=[F(abs(t)+2,S) for t in a]
    Z,Y=[F(abs(i)+abs(j)+4,S) for i,j in zip(m,n)]
    debit=(J+(1/x+14/(1+14*x))*H+14*G/(x*(1+14*x)))/4+(Z+14*Y/(1+14*x))/(10*x)
    assert bias-1/(10*x)-debit>F('.0698')
    fast,_=laplace(mm,F(33),0,s,144);slow,_=laplace(mm,beta,0,s,0)
    vp=v*(1-F(slow[0]+2,S))-reserve
    assert 0<vp<v
    # The i-th ordinary coefficient is d[i]/i!, convolution with all l>=i.
    P=[]
    for i,a in enumerate(d):
        num=sum(d[j]*(fast[j-i]+(2 if d[j]>0 else -1))*(fac(144)//fac(j-i)) for j in range(i,145))
        P.append((a*S*fac(144)-num)*R//(S*fac(144)*fac(i)))
    print('SCREEN signed Gram TV<4, support .64, mod gap >.0698, reserve/M <1e-16',flush=True)
    return P,vp
def shift_down(p,x):
    # P(x+y) rounded down at every Horner step, coefficientwise for y>=0.
    n,d0=x.numerator,x.denominator
    if not n:return p[:]
    ans=[p[-1]]
    for a in p[-2::-1]:
        ans=[a+n*ans[0]//d0]+[l+n*r//d0 for l,r in zip(ans,ans[1:])]+[ans[-1]]
    return ans
def cover(p,length):
    # Cheap one-sided Horner sufficient test, followed by exact Bernstein.
    v0=p[-1]
    for y in p[-2::-1]:
        v0=y+min(0,v0)*length.numerator//length.denominator
    if v0>=0:return 1
    n=len(p)-1
    m=[x*length.numerator**i*length.denominator**(n-i)*fac(i)*fac(n-i) for i,x in enumerate(p)]
    # i! (n-i)! homogeneous-to-Bernstein generalized Pascal transform.
    for j in range(n):
        for i in range(n,j,-1):m[i]+=m[i-1]
    return split(m)
def radial(P,vp,slabs):
    lower=[z+(R*vp*(33-beta)**j/fac(j))//1 for j,z in enumerate(P)]
    exp=[F(R*33**j,fac(j)) for j in range(144)]
    EH=[0]+[ceil(x) for x in exp];EH[-1]=ceil(exp[-1]/(1-F(66,144)))
    EL=[0]+[x//1 for x in exp]
    leaves=0
    assert slabs[0][0]==F('.68269') and slabs[-1][1]==2
    assert all(z[1]==y[0] for z,y in zip(slabs,slabs[1:]))
    for a,b,g in slabs:
        assert F('.68269')<=a<b<=2
        p=[z-(y*g.numerator+g.denominator-1)//g.denominator for z,y in zip(lower,EH if g>0 else EL)]
        try:leaves+=cover(shift_down(p,a),b-a)
        except AssertionError:
            print('failed interval',a,b,'charge',g,flush=True);raise
    print('SCREEN paid slabs',len(slabs)-1,'plus unpaid to 2; closed leaves',leaves,flush=True)
    for j in range(2,24):
        p=shift_down(P,F(j))
        z=R*vp*expdown((33-beta)*j)
        for i in range(len(p)):
            p[i]+=z//1;z=z*(33-beta)/(i+1)
        if min(p)>=0:
            print('SCREEN tail, analytic ray from',j,'total leaves before ray',leaves,flush=True)
            return
        leaves+=cover(p,F(1))
    raise AssertionError('tail not closed')
def e24(interval):
    return interval[0]*10**24//1,ceil(interval[1]*10**24)

def pi_bounds():
    def at(u):
        y=sum(F((-1)**j,(2*j+1)*u**(2*j+1)) for j in range(70))
        return y,y+F(1,141*u**141)
    a,aa=at(5);b,bb=at(239)
    return 16*a-4*bb,16*aa-4*b

def fast_self():
    # Signed distance law of balls, grouped by panel endpoint and power.
    # I_j(t)=integral_t^infty r^j exp(-B r) dr. Include (1+B*r).
    B=658*s
    z=defaultdict(F)
    for (u,vv),c0 in rows().items():
        A,H=F(u,1000),F(vv,1000)
        L,R0=abs(A-H),A+H
        if L:
            temp=3*c0/max(A,H)**3
            z[0,2]+=temp;z[L,2]-=temp
        for j,y in enumerate((0,-3*L**2*R0**2,2*R0**3+6*R0*L**2,-3*(R0**2+L**2),0,1)):
            a=3*c0*y/(16*A**3*H**3)
            z[L,j]+=a;z[R0,j]-=a
    assert sum(z0*(-x**(j+1))/(j+1) for (x,j),z0 in z.items())==0
    def integral(x,j):
        return fac(j)*sum((x*B)**i/fac(i) for i in range(j+1))/B**(j+1)
    coeff=defaultdict(F)
    for (x,j),a in z.items():
        coeff[x]-=s*F(h,M)*a*(integral(x,j)+B*integral(x,j+1))
    def decay(t):
        # Scale below 1, apply alternating series, then 9 outward fixed-point squares.
        X=t/512
        assert 0<=X<1
        a=sum((-X)**i/fac(i) for i in range(80))
        low,high=a*R//1,ceil((a+X**80/fac(80))*R)
        for _ in range(9):
            assert 0<=low<=high
            low,high=low**2//R,(high**2+R-1)//R
        return F(low,R),F(high,R)
    lo=hi=0
    for x,z0 in coeff.items():
        a,b0=sorted(z0*y for y in decay(x*B))
        lo+=a;hi+=b0
    return lo,hi

def self_interval(mm):
    # (f * psi)(0), f=1/r-q_s. Expand 1-r*q_s except rate 658;
    # the i-th EGF coefficient multiplies s^i E[distance^(i-1)]/i!.
    N=335;Z=F('.64')*s
    re,im=[1],[0]
    for _ in range(N):
        re.append(-14*re[-1]-10*im[-1]);im.append(10*re[-2]-14*im[-1])
    p=[]
    for i in range(N+1):
        x=sum(comb(i,j)*d[j]*(-33)**(i-j) for j in range(min(144,i)+1))
        y=bias*(i*(-14)**(i-1) if i>=1 else 0)
        if i>=2:y+=bias*i*(i-1)*14*(-14)**(i-2)
        y+=F(im[i]+14*i*im[i-1],10)
        p.append((i==0)-(x+v*(-beta)**i)/M-w*y)
    assert p[0]==0
    center=sum(p[i]*s**i*mm[i-1]/fac(i) for i in range(1,N+1))
    m=N-144;u=33*Z
    assert u<m+2
    bound=sum(F(abs(a),M)*Z**i/fac(i) for i,a in enumerate(d))+F(v,M)+w*(1+14*Z)*(bias*Z+F(1,10))
    err=4*bound*u**(m+1)/fac(m+1)/(1-u/(m+2))/F('.64')
    assert err<F('1e-42')
    lo,hi=fast_self()
    return center-err+lo,center+err+hi

def build():
    bw=spec()
    mm=moments()
    # The finite origin value is the derivative of 1-r*q_s at zero.
    fw=s*(F(33*d[0]-d[1]+beta*v,M)-F(h,M)-(1+bias)*w)
    assert fw>0
    H=self_interval(mm);delta=slift(mm)
    assert 0<H[0]<=H[1] and H[1]-H[0]<F('1e-35')
    pi=pi_bounds()
    C=tuple((fw-H[1-i])/2+pi[i]*bw+delta[i] for i in range(2))
    assert C[0]<=C[1]
    print('SCREEN filter self E24',*e24(H),'transfer E24',*e24(delta),flush=True)
    print('SCREEN kernel exclusive of geometry E24',*e24(C),flush=True)
    P,vp=envelope(mm)
    return C,P,vp
if __name__=='__main__':
    build()
    print('SCREEN_BUILD_PASS (paid radial check belongs to combined verifier)')
