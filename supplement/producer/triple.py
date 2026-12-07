from itertools import product
from fractions import Fraction as Q
from geometry import corner
from extended_geometry import S,certify
def check(a,m,h,b,d):
 assert 0<d<a<m<h<b
 I,M,O,D=(a,m),(m,h),(h,b),(d,a)
 for A,B in ((I,I),(I,M),(I,O),(D,I),(D,M),(D,O)):
  assert corner(A,B,a)<S[12],(A,B)
 for A,B in ((M,M),(M,O)):
  assert corner(A,B,a)<S[13],(A,B)
 assert corner(O,O,a)<=S[15]
def counts():
 for s in (0,1):
  stars=[(i,m,o) for i,m,o in product(range(16),repeat=3) if i+s+(m+o>0)<=12 and i+m+s+(o>0)<=13 and i+m+o+s<=15]
  assert max(6*i+3*m+o for i,m,o in stars)==72-6*s
