"""Rational interval cos, sin and Si for a rational argument, rounded outward.
All returned pairs are integer endpoints in units of 1/S. No host libm.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
S=10**45; M=10**115
def ceil(a,b): return -((-a)//b)
def neg(p):return -p[1],-p[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return add(a,neg(b))
def scalar(p,u):
    n,d=u.numerator,u.denominator
    x,y=p if n>=0 else p[::-1];return x*n//d,ceil(y*n,d)
def prod(a,b,scale=S):
    p=[x*y for x in a for y in b];return min(p)//scale,ceil(max(p),scale)
def down(p,u=M//S):return p[0]//u,ceil(p[1],u)
def pair(q,scale=S):return q.numerator*scale//q.denominator,ceil(q.numerator*scale,q.denominator)
def atan(a):
    v=sum((Q((-1)**j,(2*j+1)*a**(2*j+1)) for j in range(100)),Q(0))
    return (v,v+Q(1,201*a**201))
_PA,_PB=atan(5),atan(239)
PL,PU=16*_PA[0]-4*_PB[1],16*_PA[1]-4*_PB[0]
PI=pair(PL)[0],pair(PU)[1]
PM=Q(PL.numerator*10**75//PL.denominator,10**75)
assert PM<=PL<=PU<PM+Q(2,10**75)
def _series(x,kind):
    """Positive rational terms, monotone tail bounded by its first omitted term."""
    n,d=x.numerator**2,x.denominator**2
    if kind=='cos': t=(M,M); m=0
    else:t=pair(x,M);m=1
    v=t; sign=-1
    for it in range(800):
        num=n*(m if kind=='si' else 1)
        den=d*(m+1)*(m+2)*((m+2) if kind=='si' else 1)
        t=t[0]*num//den,ceil(t[1]*num,den);m+=2
        if num<den and t[1]<=M//(S*100): 
            v=add(v,(0,t[1]) if sign==1 else (-t[1],0));return v
        v=add(v,t if sign==1 else neg(t));sign=-sign
    raise ArithmeticError('series range')
@lru_cache(65536)
def phase(x):
    x=Q(x); pm=PM; n=round(x/(pm/2))
    a=x-n*pm/2
    p=down(_series(abs(a),'sin'));c=down(_series(abs(a),'cos'))
    if a<0:p=neg(p)
    # sin/cos Lipschitz 1; error on using pm instead of pi for n half-pi turns.
    error=ceil(abs(n)*S,10**75)
    p=p[0]-error,p[1]+error;c=c[0]-error,c[1]+error
    return [(p,c),(c,neg(p)),(neg(p),neg(c)),(neg(c),p)][n%4]
@lru_cache(65536)
def si(x):
    x=Q(x)
    if x<0:return neg(si(-x))
    if x<115:return down(_series(x,'si'))
    # Repeated integration by parts of int_x^inf sin(t)/t dt.
    # n endpoint terms, residual bounded by (n-1)!/x**n.
    n,d=x.numerator,x.denominator
    s,c=phase(x);osc=(c,s,neg(c),neg(s));v=scalar(PI,Q(1,2));a=pair(1/x)
    for i in range(115):
        v=sub(v,prod(osc[i%4],a))
        if a[1]<=30:
            return v[0]-a[1],v[1]+a[1]
        a=a[0]*(i+1)*d//n,ceil(a[1]*(i+1)*d,n)
    raise ArithmeticError('asymptotic failed')
def hfun(K,t):return add(scalar(si(K*t),t),scalar(phase(K*t)[1],1/K))
def kernel(K,x,r):return scalar(sub(hfun(K,x+r),hfun(K,x-r)),Q(1,2))
def kernel_d(K,x,r):return scalar(add(si(K*(x+r)),si(K*(x-r))),Q(1,2))
if __name__=='__main__':
    for x in map(Q,['0','0.001','10','98.7','115','120','130','4000']): 
        p=si(x); print(x, float(Q(p[0],S)), 'interval width', p[1]-p[0], '/', S)
