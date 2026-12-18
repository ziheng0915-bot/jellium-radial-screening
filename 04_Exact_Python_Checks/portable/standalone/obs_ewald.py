"""Ewald check for density-one BCC and FCC; pure-integer interval arithmetic."""
import sys
from math import isqrt
from fractions import Fraction as Q
from collections import Counter
from itertools import product
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit('Use Python 3.10+ without -O')

F=10**168
class Box:
    def __init__(self, x, hi=None):
        if hi is None:
            y=Q(x)*F
            self.lo,self.hi=y//1,-(-y//1)
        else:
            self.lo,self.hi=x,hi
        assert type(self.lo)==type(self.hi)==int and self.lo<=self.hi
    def __add__(self,other):
        o=box(other)
        return Box(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self):
        return Box(-self.hi,-self.lo)
    def __sub__(self,o):
        return self+(-box(o))
    def __rsub__(self,o):
        return box(o)+(-self)
    def __mul__(self,o):
        if type(o)==int:
            return Box(self.lo*o,self.hi*o) if o>=0 else Box(self.hi*o,self.lo*o)
        if isinstance(o,Q):
            return (self*o.numerator)/o.denominator
        a,b,c,d=self.lo,self.hi,o.lo,o.hi
        m=(a*c,a*d,b*c,b*d)
        return Box(min(m)//F,-(-max(m)//F))
    __rmul__=__mul__
    def __truediv__(self,o):
        if type(o)==int:
            assert o>0
            return Box(self.lo//o,-(-self.hi//o))
        o=box(o)
        assert o.lo>0
        return self*Box(F*F//o.hi,-(-F*F//o.lo))
    def __rtruediv__(self,o):
        return box(o)/self
    def sqrt(self):
        assert self.lo>=0
        return Box(isqrt(self.lo*F),isqrt(self.hi*F)+1)
    def __repr__(self):
        D=10**27
        def show(i):
            return ('-' if i<0 else '')+str(abs(i)//D)+'.'+str(abs(i)%D).zfill(27)
        return '['+show(self.lo*D//F)+','+show(-(-self.hi*D//F))+']'
def box(y):
    return y if isinstance(y,Box) else Box(y)

def atan1(q):
    p=sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(140))
    return Box(Box(p).lo,Box(p+Q(1,281*q**281)).hi)
pi=16*atan1(5)-4*atan1(239)
assert 3*F<pi.lo<pi.hi<4*F
lo,hi=F,2*F
while hi-lo>1:
    m=(lo+hi)//2
    if m**3<2*F**3:lo=m
    else:hi=m
assert lo**3<2*F**3<hi**3
a=Box(lo,hi) # side of BCC conventional cube
DB=a/2
DF=1/a
assert 4*DB.lo**3<=F**3<=4*DB.hi**3
assert 2*DF.lo**3<=F**3<=2*DF.hi**3

def exponential(y,integrated):
    # Integral from 0 to 1 of exp(-y*t*t) dt if integrated, exp(-y) otherwise.
    assert 0<y.lo<=y.hi<190*F
    term=upper=Box(1)
    for j in range(1,801):
        term=term*(-y)/j
        upper+=term/(2*j+1) if integrated else term
        if j==799:lower=upper.lo
    out=Box(lower,upper.hi)
    assert out.lo>0 and out.hi-out.lo<F//10**78
    return out

cap=84
def histogram(isbcc):
    R=isqrt(cap)
    W=Counter()
    for x,y,z in product(range(-R,R+1),repeat=3):
        n=x*x+y*y+z*z
        if 0<n<=cap and (x%2==y%2==z%2 if isbcc else (x+y+z)%2==0):W[n]+=1
    assert sorted(W.items())[:2]==([(3,8),(4,6)] if isbcc else [(2,12),(4,6)])
    return W
hb,hf=histogram(True),histogram(False)
# n>=85, count <=27n^2, each energy term <=e^-n < (3/8)^n;
# the ratio of consecutive majorants is below 1/2.
t=cap+1
assert Q(3,8)*Q((t+1)**2,t*t)<Q(1,2)
tail=54*t*t*Q(3,8)**t
assert tail<Q(1,10**30)

def energy(isbcc,h):
    D,E,mr,mk=(DB,DF,hb,hf) if isbcc else (DF,DB,hf,hb)
    ca=pi*h*D*D
    cb=pi*E*E/h
    assert min(ca.lo,cb.lo)>F and D.lo*2>F and 2*(pi*E*E).lo>F
    direct=recip=Box(0)
    root=Box(h).sqrt()
    for n,w in sorted(mr.items()):
        r=Box(n).sqrt()*D
        term=1/(2*r)-root*exponential(ca*n,True)
        assert 0<=term.lo<=term.hi
        direct+=term*w
    for n,w in sorted(mk.items()):
        recip+=exponential(cb*n,False)*w/(2*pi*E*E*n)
    J=direct+recip-root-Q(1,2)/h
    J=Box(J.lo,J.hi+Box(2*tail).hi)
    print('BCC' if isbcc else 'FCC','alpha^2/pi=',h,'direct',direct,'reciprocal',recip,'E',J)
    # Missing the background cross-plus-self correction must change the answer.
    assert (J+Q(1,2)/h).lo>Box('-1.4').hi
    return J

def verify(isbcc):
    p=energy(isbcc,Q(1))
    q=energy(isbcc,Q(9,10))
    return Box(max(p.lo,q.lo),min(p.hi,q.hi))
B=verify(True)
C=verify(False)
assert Box('-1.444230751526970063602').hi<B.lo<=B.hi<Box('-1.444230751526970063601').lo
assert Box('-1.4442').hi<C.lo<=C.hi<Box('-1.4441').lo
assert (C-B).lo>Box('.00007').hi
print('each omitted tail < 1e-30; FCC minus BCC', C-B)
print('REJECT dropping background, REJECT FCC as BCC')
print('OBSTRUCTION_EWALD_PASS')
