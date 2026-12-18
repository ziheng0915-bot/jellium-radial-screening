"""R41 k13 exact reverse graph, all 571 closed cells and five forward rows."""
from fractions import Fraction as Q
from math import isqrt,factorial
from pathlib import Path
from hashlib import sha256
import json,sys
if not __debug__ or sys.version_info<(3,10):raise SystemExit('Python 3.10+ without -O')
P=(Path(__file__).resolve().parent/'data')
unit=10**8
d,h,l,M,u,T,Y=map(Q,('.68269','.563950300360','1.120','1.17965','1.071','1.189','1.76'))
U0=dict(zip(range(66,71),map(Q,('1.071','1.075','1.075','1.081','1.081'))))
raw=(P/'geom_winner.json').read_bytes()
assert sha256(raw).hexdigest()=='ed2779cac88bf4819620d5a17d4853fdf2e3d90461fbbf375b8bb95db0905fde'
R=[tuple(map(Q,z[:7])) for z in json.loads(raw)['rows']]
assert len(R)==len(set(R))==477 and [i for i,r in enumerate(R) if r[4]==13]==list(U0)
def root(x,n=unit):return isqrt(x.numerator*n*n//x.denominator)
def sqrtbox(x,n=10**22):
 z=root(x,n)
 assert z*z<=x*n*n<(z+1)**2
 return Q(z,n),Q(z+1,n)
sql,squ=sqrtbox(Q(5))
coLo,coHi=(sql-1)/4,(squ-1)/4
def lower_cos(x):
 assert 0<x<3
 return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(10))
def arc(q,n):return sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
piU=16*arc(5,25)-4*arc(239,24)
def geom(lo,hi,p,q):
 W=hi*hi-lo*lo; L=lo*lo-q*q/4;H=hi*hi-p*p/4
 assert 0<W<2*p*p and H>L>0
 return L,H,W*W/(4*L)+(W/p)**2,W/(4*L)+W/(p*p)
def base(i):
 a,b,A,c,k,m,g=R[i]
 assert d<Q('.9')<A<a<m==b<=M and k==13 and A<U0[i]<c==g<b
 for r in (a,b):
  for s in (a,b):assert r*r+s*s-c*c<2*r*s*h
 L,H,E,_=geom(a,b,A,c)
 assert E+H<A*A
 for p,n in [(d,11),(Q('.9'),10)]:
  L,H,E,_=geom(a,b,p,A)
  z=1-(d*d-E)/(2*H)
  assert z<lower_cos(2*piU/(n+1))
  if p==d:
   x=1-g*g/(2*L); y=1-(A*A-E)/(2*H)
   assert -1<x<y<z<1 and z-x*y>0 and (1-x*x)*(1-y*y)>(z-x*y)**2
def front(i,U):
 a,b,A,c,k,m,g=R[i]
 assert U0[i]<=U<c and h*b<a and U*U<2*(1-h)*b*b
 xx=U*U-(1-h*h)*b*b
 assert xx>0
 lo,hi=sqrtbox(xx); lo+=h*b;hi+=h*b
 assert a<lo<=hi<b and lo>l
 Z=(b*b-lo*lo)/(2*U);z=(b*b-hi*hi)/(2*U)
 assert 0<z<=Z<U/2
 rho2=b*b-(U/2+Z)**2; hi2=b*b-(U/2+z)**2
 assert rho2>Q('1.0115')**2
 t=root(rho2*(5-squ)/2)
 assert t==root(hi2*(5-sql)/2) and Q(t,unit)>=T
 for t0,z0,c0,ok in [(t,Z,squ,True),(t+1,z,sql,False)]:
  w=2*Q(t0,unit)**2/(5-c0);q=w+z0*z0-U*U/4
  assert q>0 and ((1-h*h)*q*q<=h*h*U*U*w)==ok
 L,H,_,eps=geom(l,b,U,c)
 x=1-A*A/(2*H)
 assert coHi<x<Q(1,2) and eps<1-x
 yy=16*H*x*x*(1-x*x); y=root(yy); y+=int(Q(y,unit)**2<yy)
 assert Q(y-1,unit)**2<yy<=Q(y,unit)**2 and Q(y,unit)<Y
 assert T<=Q(t,unit)<Q('1.23')<Q('1.50')<Q(y,unit)
 return [i,int(U*unit),t,y]
def reverse():
 mins=[];n=0;counts=[0]*4
 for j in range(1189,1760):
  p=Q(j,1000);q=p+Q(1,1000)
  L,H,_,eps=geom(l,M,p,q)
  Z=(M*M-l*l)/(2*p)
  z=1-d*d/(2*H); y=1-u*u/(2*H)
  assert eps<1-z and 0<z<1 and -1<y<Q(1,2)
  C=2*Z*Z+q*q/2+h*(M-l)**2/(1-h)
  B=u*u/(1-h)-C
  x=1-u*u/B if B>u*u else (B-u*u)/(2*L)
  assert x>2*z*z-1
  mins.append((x-(2*z*z-1),Q(1,2)-y,1-z-eps))
  if q<=Q('1.23'): counts[0]+=1
  elif q<=Q('1.38'):
   alpha=Q('1.121');theta=Q('.691')
   assert p>=Q('1.23') and y<lower_cos(alpha) and z<lower_cos(theta) and x>coHi and 5*alpha+theta>2*piU
   counts[1]+=1
  elif q<=Q('1.50'):counts[2]+=1
  else:
   assert p>=Q('1.50') and y<coLo
   counts[3]+=1
  n+=1
 assert n==571 and sum(counts)==n
 print('slabs',n,'by J tier',counts,'minima E9: adjacency, sixth-edge, defect',*[min(x)*10**9//1 for x in zip(*mins)])
