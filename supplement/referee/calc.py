"""Independent outward fixed-point enclosures. No use of platform floating point.
Clenshaw-free; Machin, direct sine Taylor, power Si series or endpoint expansion."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
U=10**99
def ceil(a,b):return -((-a)//b)
def enc(q):
 q=Q(q);return (q.numerator*U//q.denominator,ceil(q.numerator*U,q.denominator))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 z=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]);return min(z)//U,ceil(max(z),U)
def rat(a,q):
 q=Q(q)
 if q<0:return neg(rat(a,-q))
 return a[0]*q.numerator//q.denominator,ceil(a[1]*q.numerator,q.denominator)
def widen(a,n):return a[0]-n,a[1]+n
O=(0,0);ONE=(U,U)
def inv(a):
 if a[1]<0:return neg(inv(neg(a)))
 assert a[0]>0
 return U*U//a[1],ceil(U*U,a[0])
def atan1(q):
 t=Q(1,q);s=Q(0);j=0
 while t/(2*j+1)>Q(1,U*U):
  s+=(-1)**j*t/(2*j+1);j+=1;t/=q*q
 e=t/(2*j+1);return (enc(s-e)[0],enc(s+e)[1])
PI=sub(rat(atan1(5),16),rat(atan1(239),4))
def trig(z):
 x=enc(z);n=(2*x[0]+PI[0]//2)//PI[0];w=sub(x,rat(PI,Q(n,2)));w2=mul(w,w);assert max(abs(v) for v in w)<=U
 s=w;c=ONE;a=w;b=ONE
 for j in range(1,56):
  a=rat(mul(a,w2),Q(-1,(2*j)*(2*j+1))); b=rat(mul(b,w2),Q(-1,(2*j-1)*(2*j)))
  s=add(s,a);c=add(c,b)
 # omitted cos and sin terms <1/112! <1/U.
 s=widen(s,1);c=widen(c,1);return [(s,c),(c,neg(s)),(neg(s),neg(c)),(neg(c),s)][n%4]
