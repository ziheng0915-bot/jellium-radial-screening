"""Independent arithmetic checks for the displayed analytic real-credit lemmas."""
from fractions import Fraction as Q
from math import ceil
import sys
assert __debug__ and sys.version_info >= (3,10)
a,b,H=map(Q,("1.09","1.20","1.699"))
u=Q(".232")
assert (b*b-a*a)/a<u
assert Q(".9")**2<a*a-b*b/4<=b*b-a*a/4<Q("1.07")**2
def az(d):return b*b-a*a/4+Q(".17")**2/2+d*d-a*d/2
assert max(az(0),az(u))<a*a
assert 4*b*b-H*H<H*H and Q(7,12)*b*b<a*a
for k in range(20):
    assert k*(k-1)//2>=2*k-3
    assert k*(k-1)//2>=k-1
    assert (k-11)*(k-12)>=0
# Algebra of the mean subtraction; Newton piecewise values hinge only at knots.
J=Q("4.27"); R=J-1; U=J+1; p=R/(2*J)
def g(r): return 1/max(J,r)-p/max(R,r)-(1-p)/max(U,r)
assert 0<p<1 and g(R)==g(U)==0 and g(J)==1/(2*J**2)
assert J**2-p*R**2-(1-p)*U**2==-3
def at(n,k):return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(k))
pl=16*at(5,28)-4*at(239,29)
assert ceil((2*pl-Q("4.681"))/g(J))==59
assert J-1-Q(".27")==3 and J+1+Q(".27")==Q("5.54")
assert Q("2.3")<3 and 13-Q("5.54")>7 and 13>3+U
print("R71_ANALYTIC_ARITHMETIC_PASS")
