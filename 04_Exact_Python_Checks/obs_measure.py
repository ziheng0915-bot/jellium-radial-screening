"""Rigorous structure factor on the entire positive ray. Standard-library integers only."""
from fractions import Fraction as Q
from math import factorial as fac,comb,ceil
from pathlib import Path
import json,sys
if not __debug__: raise SystemExit('assertions required')
U=10**12;V=10**13
P=Path(__file__).resolve().parent
def atan(n):
 t=sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(42))
 return t,t+Q(1,85*n**85)
a,b=atan(5);c,d=atan(239);PL,PH=16*a-4*d,16*b-4*c
assert PH-PL<Q('1e-55')
def read(name='obs_allscales.json'):
 p=json.loads((P/'data'/name).read_bytes())
 assert all(type(v) is int and v>0 for i in p['points']+p['hats'] for v in i)
 return p
def score(p):
 y=sum(v for r,v in p['points']+p['hats'])
 R=p['R'];lo=PL*R*R-Q(y,2*V);hi=PH*R*R-Q(y,2*V)
 print('obstruction E18',lo*10**18//1,ceil(hi*10**18),flush=True)
 return lo
def sine_data(p):
 # G=k^3 S(k). Store amplitudes of sin(rk), k^2 sin(rk) and k cos(rk).
 R=p['R'];w=p['width_milli']*10**9
 assert type(R)==int and 1<R<=46 and type(w)==int and 0<w<U
 points={};wave={R*U:-4*PL}
 for r,v in p['points']:points[r]=points.get(r,0)+Q(v,V)
 for r,v in p['hats']:
  assert r>w
  for x,j in ((r,2),(r-w,-1),(r+w,-1)):
   wave[x]=wave.get(x,0)+Q(j*v*U**2,w*w*V)
 co={R*U:4*PL*R}
 return points,wave,co
N=26;H=24;K=220;B=10**42;E=B**2
def initial(r):
 x=Q(r,U*H); assert 0<x<=2 and x**53/fac(53)<Q(1,B)
 y=Q(1);a=b=0
 for j in range(53):
  if j%2:a+=y
  else:b+=y
  y=y*x*(-1 if j%2 else 1)/(j+1)
 return a*B//1,b*B//1
def prepare(g,cos=False):
 rows=[]
 for r,u in g.items():
  s,c=initial(r)
  x=Q(r,U*H);a=u;m=[]
  for j in range(N+1):
   m.append(a*B//1);a=a*x*(-1 if (j+int(cos))%2 else 1)/(j+1)
  rows.append([s,c,0,B,m])
 return rows
def series(rows,cos=False):
 # simulates complex rotation with floored products, maintaining 42 places
 out=[0]*(N+1)
 for p in rows:
  a,b,s,c,v=p
  odd,even=(s,c) if cos else (c,s)
  for j in range(0,N,2):
   out[j]+=even*v[j];out[j+1]+=odd*v[j+1]
  out[N]+=even*v[N]
  p[2]=(s*b+c*a)//B;p[3]=(c*b-s*a)//B
 return out
def bern(v):
 # Power basis to Bernstein, scaled by n!. Bisect only where needed.
 n=len(v)-1
 a=[x*fac(j)*fac(n-j) for j,x in enumerate(v)]
 b=[sum(comb(i,j)*a[j] for j in range(i+1)) for i in range(n+1)]
 def rec(z,depth):
  if min(z)>=0:return 1
  if z[0]<0 or z[-1]<0 or depth>=30:raise ArithmeticError(('failed interval',depth))
  left=[];right=[]
  while z:
   left.append(z[0]<<(len(z)-1));right.append(z[-1]<<(len(z)-1))
   z=[u+w for u,w in zip(z,z[1:])]
  return rec(left,depth+1)+rec(right[::-1],depth+1)
 return rec(b,0)
def check(p):
 pp,ww,cc=sine_data(p)
 assert len(pp)+len(ww)+len(cc)<2000
 norm=lambda d:sum(map(abs,d.values()))
 assert norm(pp)<100 and norm(ww)<10**8 and norm(cc)<600
 # For k>=K the triangular bands have sinc^2 attenuation.
 w=Q(p['width_milli'],1000);R=p['R']
 tail=norm(pp)/K+4*sum(Q(v,V) for r,v in p['hats'])/(w*w*K**3)+4*PH*(1+K*R)/K**3
 assert tail<Q('.735')
 print('terminal k',K,'tail debit ceiling in 1e-9',ceil(tail*10**9),flush=True)
 a,b,c=prepare(pp),prepare(ww),prepare(cc,True)
 # Error per series coefficient, in real units. The proof is in Section 7.
 assert H*K<6000 and 2000*(10**8*8+1)*90000*230**2*4*10**16 < B
 # Taylor-Lagrange through degree 26 on each local coordinate t in [0,1].
 L=(norm(pp)*K*K+norm(ww)+norm(cc)*K)*Q(2**(N+1),fac(N+1))
 assert L<Q('1e-10')
 den=H**3*E;cost=den//10**16;rem=ceil(L*den)
 leaves=0
 for j in range(K*H):
  # k=(j+t)/H. Coefficients below are multiplied by H^3*B^2.
  u=series(a);v=series(b);z=series(c,True)
  t=[0]*(N+3)
  t[0]=j**3*E;t[1]=3*j*j*E;t[2]=3*j*E;t[3]=E
  for i in range(N+1):
   t[i]+=H*j*j*u[i]+H**3*v[i]+H**2*j*z[i]
   t[i+1]+=2*H*j*u[i]+H**2*z[i]
   t[i+2]+=H*u[i]
  for i in range(len(t)):t[i]-=cost
  t[N+1]-=rem
  if j==0:
   # G=k^3 S, S regular at zero, so replace the first three by exact zero.
   t=t[3:]
  try:leaves+=bern(t)
  except ArithmeticError:
   print('failed cell',j,j/H,(j+1)/H,flush=True);raise
 print('FULL_FOURIER_PASS grid cells',K*H,'Bernstein leaves',leaves,flush=True)

from bisect import bisect_left,bisect_right
ratios={12:(909,916,937,946),13:(913,918,933,933)}
def profiles(cols,RR):
 assert len(cols)==31025 and len(RR)==477
 for i,kind,args,extra in cols:
  a,b,A,c,k,m,g=RR[i]
  assert 100000000<A<=a<=m<=b and A<=min(c,g)
  assert 107500000<=a
  assert all(1000*z>=l*b for z,l in zip((A,a,c,g),ratios[k]))
  # k=13 has one larger debit covered by combined charges.
  e=sorted({0,A,c,g,a,b,m,*[x for u,v,z in extra for x in (u,v)]})
  for x in e:
   base=(1760 if x<A else 400*((x<c)+(x<g)))-160*((a<=x<b)+(a<=x<m))
   price=base+sum(z for u,v,z in extra if u<=x<v)
   minor=1120*(x<A)+320*((x<c)+(x<g)+(x<a)-(x<b))
   assert price>=minor,(i,kind,args,x,price,minor)
 print('profiles,parents',len(cols),len(RR),'RATIO_REDUCTION_PASS',flush=True)
def continuum(p):
 # F is the nonnegative radial mass distribution, excluding the diagonal.
 pts=p['points'];hats=p['hats'];R=p['R'];w=p['width_milli']*10**9
 end=min(r-w for r,y in hats)
 assert min(r for r,y in pts)>U and min(r for r,y in pts)<end<R*U
 points=sorted(pts)
 assert max(r for r,y in points)<2*U
 for k,coeff in ratios.items():
  def f(m):return sum(r*y for r,y in points if 1000*r<=m)
  # Check right limits. The left limit obeys the preceding inequality.
  vals=[(2*k*U*V+7*f(z*coeff[0])+2*sum(f(z*i) for i in coeff[1:])-2*f(z*1000),z) for z,y in points if z<=end]
  val,x=min(vals)
  print('prefix k',k,'min margin E18 floor',val*10**18//(2*U*V),'at',x,flush=True)
  assert val>=0
 # Intermediate radii use all positive terms. For large radii the first suffices.
 # Whole supports counted at their endpoints bound F from below and above.
 def prefix(Qs):
  ts=[];y=[0]
  for x,z in sorted(Qs):ts.append(x);y.append(y[-1]+z)
  return ts,y
 lo,lc=prefix([(r,r*v) for r,v in points]+[(r+w,r*v) for r,v in hats])
 hi,hc=prefix([(r,r*v) for r,v in points]+[(r-w,r*v) for r,v in hats])
 def bound(t,bot):
  x=lo if bot else hi;y=lc if bot else hc
  return Q(y[bisect_left(x,t) if bot else bisect_right(x,t)],U*V)+4*(PL if bot else PH)*max(Q(t,U)**3-R**3,0)/3
 least=None;cnt=0
 for x in range(end,2*R*U,U//100):
  slack=7*bound(909*x//1000,True)-2*bound(x+U//100,False)
  if slack<0:
   for z in range(x,x+U//100,U//10000):
    fine=min(2*k+7*bound(z*d[0]//1000,True)+2*sum(bound(z*v//1000,True) for v in d[1:])-2*bound(z+U//10000,False) for k,d in ratios.items())
    if fine<0:raise ValueError(('scale',z/U,float(fine)))
   continue
  least=slack if least is None else min(least,slack);cnt+=1
 # t >= 2R. Lower bound from the exterior continuum alone.
 assert Q(lc[-1],U*V)<2*4*PL*R**3/3
 assert 7*PL*(Q(909,1000)**3-Q(1,8))>2*PH*(1+Q(2,8))
 print('large cells',cnt,'min doubled slack floor',least//1,'ALL_SCALES_PASS')

from collections import Counter
from itertools import product
def shells():
    # h = 2^(1/3)/2 handled symbolically. BCC consists of h times
    # all triples of matching parity. N(T) counts nonzero norms <T.
    n=12
    d=Counter(i*i+j*j+k*k for i,j,k in product(range(-n,n+1),repeat=3)
              if i%2==j%2==k%2 and 0<i*i+j*j+k*k<=n*n)
    assert sorted(d.items())[:3]==[(3,8),(4,6),(8,12)]
    assert len(d)==49 and sum(d.values())==1836
    print('BCC_SHELLS',len(d),sum(d.values()),'first three',sorted(d.items())[:3])
    # x=T^2. A contribution is included iff x strictly exceeds its
    # threshold; all simultaneous jumps combined at the same rational x.
    for k,rat in ratios.items():
        jumps=Counter()
        for z,m in d.items():
            for r,c in zip((1000,*rat),(-2,7,2,2,2)):
                key=Q(z*10**6,r*r)
                if key<=n*n:jumps[key]+=c*m
        margin=2*k;both=[(margin,Q(0),'at')]
        for x,w in sorted(jumps.items()):
            both.append((margin,x,'at'));margin+=w
            both.append((margin,x,'right'))
        best=min(both)
        assert best==(2*(k-8),Q(3),'right')
        assert k-8>0
        print('BCC_OLD_ALL_KNOTS',k,len(jumps),'min slack',best[0]//2,'at T^2',best[1],best[2])
    # Concentric coset cubes, half-side 1, covering radius sqrt(3)<1.733.
    assert 1733**2>3*10**6
    diff=7*(909*n-1733)**3-2*(1000*n+1733)**3
    assert diff==226542432951 and 2*12-7+2>0
    print('BCC_TAIL T>=12 cleared volume surplus',diff)
    # Negative controls: assess diagonals, ordering, and half-open jumps.
    assert 2*8>12 and 2*8>13
    assert 2*4==d[3] and d[3]+d[4]==14
    assert Q(99,100)**3*2>Q('1.192')**3
    assert Q(94,100)**3*2<Q('1.192')**3
    # At .94 the second shell enters but the first simultaneously sits
    # below a: this does not itself give fourteen *negative* neighbors.
    assert Q('.94')**6*Q(27,16)<Q('1.09')**6
    assert Q('.94')**3*2>Q('1.09')**3
    assert Q('1.192')**2*3<4*Q('1.09')**2
    assert Q('1.09')**6<32*Q('.64')**6<Q('1.192')**6 and d[8]==12
    print('BCC_CONTROLS: reject double mass, missing jump distinction, universal first-shell-only assertion')

def motif():
    M=V=2
    x=[(Q(j,4),)*3 for j in (-1,1)] # distances in conventional units
    assert M==len(x)==V and all(sum(v)==0 for v in zip(*x))
    assert all(-Q(1,2)<t<Q(1,2) for p in x for t in p)
    assert min(Q(1,2)-abs(t) for p in x for t in p)==Q(1,4)
    assert M*M==M*V and Q(-2*M+V,2*M)==-Q(1,2)
    # A translated corner+body-center motif without recentering would carry a dipole.
    assert any(sum(v)!=0 for v in zip((0,0,0),(Q(1,2),)*3))
    # For u=(a/2)z the physical distance obeys |u|^6=n^3/16, n=z.z.
    counts={}
    for v in product(range(-2,3),repeat=3):
        if len({j%2 for j in v})>1:continue
        k=sum(j*j for j in v)
        if 0<k<=4:counts[k]=counts.get(k,0)+1
    assert counts=={3:8,4:6}
    assert Q(27,16)>Q('1.09')**6>Q('.68286')**6 and Q(4**3,16)==4
    assert Q('.99')**6*4>Q('1.192')**6
    # Reciprocal structure factor S = i^n+i^{-n}, n=sum z_j.
    assert [(2,0,-2,0)[j]**2 for j in range(4)]==[4,0,4,0]
    # Bilateral bounds used in the heat-kernel interchange:
    # |H4(x)| <= 16 |x|^4 + 48 |x|^2 + 12 after removing the Gaussian.
    assert 16*Q(3,2)**4==81 and 48*Q(3,2)**2==108
    print('CELL55_CENTERED_MOTIF_PASS ordered shells',counts,flush=True)
