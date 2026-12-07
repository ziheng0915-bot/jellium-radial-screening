"""Exact rank-3 obstruction and all integer guard states. c's from inherited caps."""
from fractions import Fraction as Q
from itertools import product
from extended_geometry import S,certify
from geometry import c12,c13
from triple import check
def rank4(K,L):
 A,B=S[K],S[L]
 m=(A+B)/2
 # ||E||2<=||E||infty since E symmetric; base has lambda_min=1-m.
 assert 0<m<1 and 1-m>3*(B-A)/2 and A<B
 return 1-m-3*(B-A)/2
def prefix(n):return int(n>0)+int(n>=4)
def verify():
 for K,L in [(12,15),(12,16),(13,16)]:
  margin=rank4(K,L)
  for s in (0,1):
   stars=[(i,o) for i,o in product(range(L+1),repeat=2) if i+s+prefix(o)<=K and i+o+s<=L]
   assert max(3*i+o for i,o in stars)==3*(K-s)
   assert max(2*i+o for i,o in stars)>2*(K-s)
  print('cap',K,L,'weight 3:1; lambda_min >=',margin)
 for K in (12,13):rank4(K,15)
 for s in (0,1):
  stars=[(i,m,o) for i,m,o in product(range(16),repeat=3) if i+s+prefix(m+o)<=12 and i+m+s+prefix(o)<=13 and i+m+o+s<=15]
  assert max(4*i+2*m+o for i,m,o in stars)==48-4*s
  assert max(3*i+m+o for i,m,o in stars)==36-3*s
  assert any(4*i+2*m+o>48-4*s for i,m,o in product(range(16),repeat=3) if i+s+(m+o>0)<=12 and i+m+s+(o>0)<=13 and i+m+o+s<=15)
 print('3-colour maxima 48,44; old prefix relaxation fails new 4:2:1 test')
