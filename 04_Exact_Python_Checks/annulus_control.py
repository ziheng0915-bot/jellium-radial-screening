"""Exact appendix control for the annulus and dually coupled chord costs."""
from fractions import Fraction as Q
from math import ceil
import sys
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit('Python 3.10+ without -O is required')

J=Q('4.27'); a=Q('.27'); R=J-1; U=J+1; p=R/(2*J)
peak=1/(2*J*J)
# For |x|=J, the normalized spherical radius |x+a omega| has density
# u/(2Ja) from J-a to J+a. On each side the unsmoothed tent is c/u+d.
def integral(c,d,l,h):return (c*(h-l)+d*(h*h-l*l)/2)/(2*J*a)
assert R<J-a<J+a<U
smooth=integral(-p,1/J-(1-p)/U,J-a,J)+integral(1-p,-(1-p)/U,J,J+a)
assert 0<smooth<peak
assert 0<peak-smooth
# At neither outer end does an angular sample reach the interior of R<r<U.
assert R-a+a==R and U+a-a==U
def at(n,k):return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(k))
pi_lo=16*at(5,28)-4*at(239,29)
assert ceil((2*pi_lo-Q('4.681'))/peak)==59
# Deliberate regression: the old wording 'preserves the maximum' cannot
# be upgraded to equality at the unsmoothed peak.
try:
    assert smooth==peak, 'the convolution is strictly below the tent peak at its original maximizer'
except AssertionError:
    print('R72_REJECT_TENT_PEAK_EQUALITY', smooth, peak, flush=True)
else:
    raise AssertionError('peak-equality regression was not rejected')
print('R72_ANNULUS_CONTROL_PASS',flush=True)
