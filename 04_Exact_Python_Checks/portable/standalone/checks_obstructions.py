"""Optional Section 7 checks. This driver is NOT a physical-energy verifier.
No access to prior runs, archived source code or third-party packages.
"""
import sys,json,hashlib
from pathlib import Path
from fractions import Fraction as Q
from math import factorial as fac,ceil,lcm,comb
if not __debug__ or sys.version_info<(3,10):raise SystemExit('Python 3.10+, no -O')
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P))
import obs_measure as om
from obs_mix import exact_q
A=om.read()
assert hashlib.sha256((P/'data/obs_allscales.json').read_bytes()).hexdigest()=='1054d91cf3656132ea92ffbc52d6969f8609c0d26a5637cc637de7801ee4abc7'
assert len(A['points'])==44 and len(A['hats'])==509 and A['R']==40 and A['width_milli']==75
Dg=om.score(A);om.check(A)
assert Dg>=Q('1.447903430984131540')
om.continuum(A);om.shells();om.motif()
import obs_ewald as ew
Db=Q(-ew.B.hi,ew.F)
from geom_catalogue import RR,enumerate_cols
cols=enumerate_cols()
om.profiles(cols,RR)
mixed=exact_q(A,Dg,Db)
from screen import build,s,M,R,beta,radial
Ckernel,P0,vp=build()
assert R==10**100 and beta==Q('1.37') and s==Q('.999824805135299337') and M==1000000006559249877727211
# q* is nonnegative on the bands. Verify on the entire ray from r=1.192.
# Use the genuine minorant, not a stored R54 lower polynomial or C_0.
assert vp>0
E=10**24
g0=json.loads((P/'data/geom_g0.json').read_bytes())
assert len(g0['idx'])==len(g0['weights'])==702 and len(set(g0['idx']))==702
assert sum(w>0 for w in g0['weights'])==425 and not g0['v'] and g0['u']>0
assert all(0<=i<len(cols) for i in g0['idx']) and all(w>=0 for w in g0['weights'])
B=[v+(R*vp*(33-beta)**i/fac(i))//1 for i,v in enumerate(P0)]
J=[0]+[33**i*R//fac(i) for i in range(144)]
H=[0]+[ceil(Q(33**i*R,fac(i))) for i in range(144)];H[-1]=ceil(H[-1]*Q(144,144-66))
# The first interval has no bands and is ignored (trivial negative guard).
# Giving it a weak lower test lets us reuse the full ray checker unchanged.
r0=Q('1.192')*s
radial(P0,vp,[(Q('.68269'),r0,-Q(M)*10**50),(r0,Q(2),Q(0))])
def ev(p,x):
 y=p[-1];w=1
 for c in p[-2::-1]:
  w*=x.denominator;y=y*x.numerator+c*w
 return y
def low(r):
 x=r*s
 assert Q('.68269')<=x<=Q('2')
 a=ev(B,x);return Q((Q(a,ev(H if a>0 else J,x))*s*E/M)//1,E)
fee=Q('181.9636')*g0['u'];steps=[]
for i,w in zip(g0['idx'],g0['weights']):
 if not w:continue
 j,_,_,ex=cols[i]
 l,h,T,C,k,m,g=RR[j];fee+=w*k
 for a,b,f in [(T,C,400),(T,g,400),(l,h,-160),(l,m,-160),*ex]:
  steps.append((a,b,f*w))
fee*=s/(2*M)
Cprice=Q(ceil((Ckernel[1]+fee)*E),E)
def column(r):
 x=r*s*10**8
 assert x>max(c[2] for c in RR) and r>=Q('1.09')
 p=325*(r-Q('1.141'))**2-Q('13.8324') if r<=Q('1.192') else Q(0)
 return s/M*(Q(sum(f for a,b,f in steps if a<=x<b),320)+p*g0['u'])

m=[(Q(r,10**12),Q(r*w,10**25)) for r,w in A['points']]
S=sum(low(r)*w for r,w in m)/2
T=sum(column(r)*w for r,w in m)/2

from obs_measure import PL,PH
def down(x):return (x*E)//1
def up(x):return ceil(x*E)
assert len(m)==44 and len(A['hats'])==509 and A['width_milli']==75 and A['R']==40
assert all(r>Q('1.09') and low(r)>=column(r) for r,w in m)
assert max(b for _,b,f in steps if f<0)<Q('1.192')*s*10**8
assert min(Q(r,10**12)-Q('.075') for r,z in A['hats'])>Q('1.192')
assert Dg==1600*PL-Q(sum(z for r,z in A['points']+A['hats']),2*10**13)
print('E24 fee floors, ordered atom half q-lower, price, aggregate slack lower',*[down(x) for x in [fee,S,T,fee+T]])
print('atom-only G upper E24',up(Cprice-Dg-fee-S),'arbitrary screen fixed-pricing cost floor E24',down(Dg+fee+T))
# On x=s*r the recomputed q* minorant is s/M times B(x)/(x*exp(33x)*10^100).
# Use homogeneous Bernstein ratios, with positive denominator and positive lower bound only.
def bern(p,l,h):
 n=len(p)-1; d=lcm(l.denominator,h.denominator);u=int(d*l);v=int(d*(h-l))
 m=[p[-1]];den=1
 for w in p[-2::-1]:
  den*=d;m=[u*t+z for t,z in zip(m+[0],[0]+m)];m[0]+=den*w
 b=[z*v**i*fac(i)*fac(n-i) for i,z in enumerate(m)]
 for i in range(n):
  for j in range(n,i,-1):b[j]+=b[j-1]
 return b
def slab(a,b):
 l=a*s;h=b*s
 assert Q('.68269')<=l<h<=2
 aa=bern(B,l,h);bb=bern(H,l,h)
 assert min(bb)>0
 if min(aa)<0:
  assert a>Q('1.192')
  return Q(0)
 return Q(min((u*s.numerator*E)//(v*M*s.denominator) for u,v in zip(aa,bb)),E)
# First four triangular bands; include up to r=2. The rest has nonnegative q* by R57.
left=Q('.075')
def mass(t,a,b):
 return ((b**3-a**3)/3-(t-left)*(b*b-a*a)/2)/left**2 if b<=t else ((t+left)*(b*b-a*a)/2-(b**3-a**3)/3)/left**2
sh=Q(0)
for r,z in A['hats']:
 t=Q(r,10**12)
 if t-left>=2:continue
 n=15;edges=[t+i*left/n for i in range(-n,n+1)]
 assert sum(mass(t,a,b) for a,b in zip(edges,edges[1:]))==t
 for a,b in zip(edges,edges[1:]):
  if a>=2: continue
  b=min(b,Q(2))
  assert a>=Q('1.192') and (b<=t or a>=t)
  m0=mass(t,a,b)
  assert m0>0
  sh+=m0*slab(a,b)*Q(z,2*10**13)
cap=Cprice-Dg-fee-S-sh
print('E24 hats lower,G upper,C lower',down(sh),up(cap),down(Dg+fee+S+sh))

assert down(Dg+fee+T)>=1447939287550400765857106
assert down(Dg+fee+S+sh)>=1447957983080210719153961
assert up(cap)<=95944387842362061687
assert min(mixed,Dg,Dg+fee+S+sh,Dg+fee+T)>Q('1.447')>Q(-ew.B.lo,ew.F)
print('R71_OBSTRUCTIONS_PASS')
