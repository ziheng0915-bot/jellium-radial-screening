"""Independent four-colour cap audit via exact corner-dot compatibility cliques.
Cap K=12,13 uses inherited lower bounds for 13- and 14-point optimal cosines;
K=15,16 uses pinned Delsarte polynomials (standard addition theorem).
"""
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
from functools import lru_cache
from polynomial import Bernstein
import json
P=Path(__file__).resolve().parent
D=json.loads((P.parent/'data/cap_inequalities.json').read_bytes())['certificates']
S={12:Q('.542636486829'),13:Q('.563950300360'),15:Q(D['15']['cosine']),16:Q(D['16']['cosine'])}
@lru_cache(None)
def caps():
 for k in (15,16):
  row=D[str(k)]; w=list(map(Q,row['coefficients']));assert w[0]==1 and min(w)>=0 and sum(w)<k+1
  # Legendre coefficient generation directly, using derivative Rodrigues expansion.
  from math import factorial,comb
  poly=[Q()]*len(w)
  for n,u in enumerate(w):
   for j in range(n//2+1):
    poly[n-2*j]-=u*Q((-1)**j*factorial(2*n-2*j),2**n*factorial(j)*factorial(n-j)*factorial(n-2*j))
  Bernstein().finite(poly,Q(-1),S[k],'Legendre sign')
 for v in S.values():
  # Gram of 4 directions pairwise in [v,S16] cannot have rank <=3.
  m=(v+S[16])/2;assert (1-m)-3*(S[16]-m)>0 and m>0
 # Standard Ramsey recurrence used exactly here (not empirical 4-clique check).
 def R(a,b):return b if a==2 else a if b==2 else R(a-1,b)+R(a,b-1)
 assert R(3,4)==10
@lru_cache(None)
def support(points):
 caps();a,m,n,h,b,d=map(Q,points);assert 0<d<a<m<n<h<b
 boxes=((a,m),(m,n),(n,h),(h,b),(d,a))
 # For fixed t, dot envelope (u^2+t²-a²)/(2ut) has no interior maximum:
 # if t²>=a² convex; if t²<a² strictly increasing. Then interchange u,t.
 C=[[max((u*u+t*t-a*a)/(2*u*t) for u,t in product(v,w)) for w in boxes] for v in boxes]
 assert all(C[i][j]<=S[16] for i in range(5) for j in range(5) if (i,j)!=(4,4))
 masks=[]
 for K,v in S.items():
  for ncore in range(6):
   for g in combinations(range(5),ncore):
    if any(C[i][j]>=v for i in g for j in g if (i,j)!=(4,4)):continue
    u=tuple(i for i in range(5) if i not in g and all(C[i][j]<v for j in g))
    masks.append((K,g,u))
 def ps(n,r):
  if r==1:yield (n,);return
  for i in range(n+1):
   for v in ps(n-i,r-1):yield (i,)+v
 byguard=[[],[]]
 for guard in [0,1]:
  for count in range(17-guard):
   for ns in ps(count,4):
    nt=ns+(guard,)
    for K,g,u in masks:
     b=sum(nt[i] for i in u);lb=(1 if b>=1 else 0)+(1 if b>=4 else 0)+(1 if b>=10 else 0)
     if sum(nt[i] for i in g)+lb>K: break
    else:byguard[guard].append(ns)
 return byguard
def check(points,w,C,C1):
 ba=support(tuple(points));assert len(w)==4 and all(isinstance(i,int) and i>0 for i in w)
 v=[max(sum(a*b for a,b in zip(w,z)) for z in st) for st in ba]
 assert v==[C,C1],('bad four-colour cap',v,[C,C1])
 return v
