"""Run: python -I -S -B referee/sa5_gates.py PATH/TO/standalone; no -O."""
from fractions import Fraction as Q
from math import comb
import sys
from pathlib import Path
if not __debug__ or sys.version_info < (3,10): raise SystemExit("Python 3.10+, no -O")
p=[1,-8,-12,24,38,8,-12,-24,1]
q=[-1,0,3,-2,4]
def ev(c,x):return sum(a*x**i for i,a in enumerate(c))
# Ten evaluations certify polynomial identities of degree <=9 over Q.
for x in range(10):
    a=4*x*x*(1-x*x); b=4*x**4-(1-x*x)**2
    assert (a+b)**2*(1+2*x)-(b-a)**2==2*x*ev(p,x)
    assert 4*x**4-(1-x)**2*(1+2*x)==ev(q,x)
z=[sum(c*comb(i,k)*2**k*2**(8-i)*comb(8-i,j-k) for i,c in enumerate(p) for k in range(min(i,j)+1)) for j in range(9)]
assert z[0]==-191 and min(z[1:])>0
print('transformed 13',z)
for c,n in [(p,542636486829),(q,563950300360)]:
    assert ev(c,Q(n,10**12))<0<ev(c,Q(n+2,10**12))
    print('gate',n,'strict')
w=Q(54,100)
assert 8*w**2*(1+2*w)/(1+w)**4>Q(4,5)
assert 2*w/(1+w)>Q('.7') and 2*w/(Q('1.2')+Q('.8')*w*w)>Q('.75')
assert 2*Q('.7')*Q('.75')>1
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import obs_ewald as e
assert Q('1.444230751526970063601369256')<=Q(-e.B.hi,e.F)<=Q(-e.B.lo,e.F)<=Q('1.444230751526970063601369257')
d=[Q(s) for s in ['1.447903430984131540','1.447786676504188376887407','1.447957983080210719153961','1.447939287550400765857106']]
assert Q(-e.B.lo,e.F)<Q('1.447')<min(d)<=max(d)<Q('1.448053927419448491963051')
print('SA5_GATES_PASS')
