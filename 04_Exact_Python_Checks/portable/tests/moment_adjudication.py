"""Read signed ball coefficients, integrate direct intersection densities, compare 501 moments."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from collections import defaultdict

if not __debug__ or sys.version_info<(3,10) or len(sys.argv)!=2:
    raise SystemExit("python -I -S -B moment_adjudication.py STANDALONE")
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import screen

def mul(a,b):
    result=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            result[i+j]+=u*v
    return result

parts=defaultdict(Q)
for (a,b),z in screen.rows().items():
    lo,hi=abs(a-b),a+b
    # r<lo: smaller ball is fully contained in the larger; the relative
    # vector is uniform inside the corresponding density plateau.
    parts[(lo,2)]+=z*Q(3,max(a,b)**3)
    # For lo<=r<=hi use r^2 times the circular-cap overlap divided by
    # the two ball volumes. Convert the integral into an endpoint difference.
    coefficient=Q(3,16*a**3*b**3)
    for j,v in enumerate(mul([hi**2,-2*hi,1],[-3*lo**2,2*hi,1]),1):
        parts[(hi,j)]+=z*coefficient*v
        parts[(lo,j)]-=z*coefficient*v
direct=[sum(v*Q(x**(n+j+1),n+j+1) for (x,j),v in parts.items() if v)/1000**n
        for n in range(501)]
assert direct==screen.moments() and direct[0]==direct[2]==0 and direct[4]>0
print("R73_MOMENT_INTEGRATION_PASS",len(direct),flush=True)
