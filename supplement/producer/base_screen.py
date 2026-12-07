"""Exact certification of the radial and spectral inequalities for a pure Laguerre screen."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
import math
from math import comb, factorial, prod
from pathlib import Path
import sys

TICK = 10**12
FIX = 10**29


def need(condition,message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def decimal(ticks):
    return f"{'-' if ticks<0 else ''}{abs(ticks)//TICK}.{abs(ticks)%TICK:012d}"


def ataninv(q):
    # An even number of terms gives the lower Machin bound.
    terms = [Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(42)]
    return sum(terms),sum(terms[:-1])


ATAN5_LO, ATAN5_HI = ataninv(5)
ATAN239_LO, ATAN239_HI = ataninv(239)
MACHIN_LO = 16*ATAN5_LO-4*ATAN239_HI
MACHIN_HI = 16*ATAN5_HI-4*ATAN239_LO
PI_LO = Q((MACHIN_LO*FIX)//1,FIX)
PI_HI = Q(math.ceil(MACHIN_HI*FIX),FIX)


def chebyshev(n):
    """T_j(2t-1), for j from zero to n, in ascending powers of t."""
    prev, current = [1],[-1,2]
    yield prev
    for _ in range(n):
        yield current
        following = [0]*(len(current)+1)
        for i,v in enumerate(current):
            following[i] -= 2*v
            following[i+1] += 4*v
        for i,v in enumerate(prev):
            following[i] -= v
        prev,current = current,following


def shift(poly,offset):
    """Coefficients of p(x+offset)."""
    return [sum(v*comb(j,i)*offset**(j-i) for j,v in enumerate(poly[i:],i))
            for i in range(len(poly))]


class Bernstein:
    """Integer de Casteljau subdivision on Bernstein coefficients."""

    def __init__(self):
        self.boxes = 0
        self.depth = 0

    def sign(self,coefficients,stage):
        common = math.lcm(*(x.denominator for x in coefficients))
        stack = [([int(x*common) for x in coefficients],0)]
        while stack:
            row,depth = stack.pop()
            self.boxes += 1
            self.depth = max(self.depth,depth)
            if min(row)>=0:
                continue
            need(row[0]>=0 and row[-1]>=0 and depth<55,
                 f"Bernstein sign failed ({stage}) at depth {depth}")
            left,right = [row[0]],[row[-1]]
            degree = len(row)-1
            while len(row)>1:
                row = [u+v for u,v in zip(row,row[1:])]
                left.append(row[0])
                right.append(row[-1])
            # The j-th de Casteljau row has a missing denominator 2**j.
            # Multiply every coefficient by the same 2**degree.
            left = [v<<(degree-j) for j,v in enumerate(left)]
            right = [v<<(degree-j) for j,v in enumerate(right)]
            stack.extend(((left,depth+1),(right[::-1],depth+1)))

    def finite(self,poly,left,right,stage):
        degree = len(poly)-1
        parts = [c*(right-left)**j/comb(degree,j)
                 for j,c in enumerate(shift(poly,left))]
        self.sign([sum(parts[j]*comb(i,j) for j in range(i+1))
                   for i in range(degree+1)],stage)

    def ray(self,poly,left,scale,stage):
        # Substitute x = left + scale*u/(1-u), then clear (1-u)**degree.
        degree = len(poly)-1
        self.sign([c*scale**j/comb(degree,j)
                   for j,c in enumerate(shift(poly,left))],stage)


@lru_cache(maxsize=None)
def tammes_ratio(k):
    need(k in (12,13),"bad band geometry")
    # Optimal cosine enclosures from previous, using the 13- and 14-point
    # theorems. Check the algebraic isolation independently of band data.
    if k==12:
        poly = [1,-8,-12,24,38,8,-12,-24,1]
        lo,hi = Q(".542636486829"),Q(".542636486831")
        ratio = Q("1.0455")
    else:
        poly = [-1,0,3,-2,4]
        lo,hi = Q(".563950300360"),Q(".563950300362")
        ratio = Q("1.0708")
    evaluate = lambda x: sum(c*x**i for i,c in enumerate(poly))
    derivative = shift([i*c for i,c in enumerate(poly) if i],lo)
    lower = sum(min(0,c)*(hi-lo)**i for i,c in enumerate(derivative) if i)
    upper = sum(max(0,c)*(hi-lo)**i for i,c in enumerate(derivative) if i)
    need(evaluate(lo)*evaluate(hi)<0 and
         (derivative[0]+lower>0 or derivative[0]+upper<0),"Tammes root isolation")
    need(1-1/(2*ratio*ratio)<lo,"Tammes cap threshold")
    return ratio


def check_geometry(a,b,k,w):
    need(k in (12,13) and 0<a<b and w>=0,"bad band geometry")
    t = b/a
    need(t<=tammes_ratio(k) and t*t-t-1<0,"bad band geometry")
    d = b-a*a/b
    cut = Q(math.ceil(d*10000),10000)
    need(0<d<=cut<a,"invalid guard rounding")
    law = lambda x,y: (x*x+y*y-a*a)/(2*x*y)
    need(all(law(x,y)<=law(b,b) for x in (d,a,b) for y in (a,b)),
         "projected corner fails")
    return cut


def verify_primal(row,negative=False):
    n,den,alpha = row["n"],row["scale"],Q(row["alpha"])
    need(type(n) is int and n>=0 and type(den) is int and den>0 and alpha>0,
         "invalid primal basis")
    ints = row["c"]
    need(len(ints)==n+1 and all(type(v) is int for v in ints),"integer coefficients")
    c = [Q(v,den) for v in ints]
    if negative:
        c[-1] = -((-1)**n)*abs(c[-1] or Q(1,1000))
        c[0] += 1-sum(c)
    need(sum(c)==1,"normalization")
    p = [sum(c[j]*comb(j,h)*(-1)**h for j in range(h,n+1))/factorial(h)
         for h in range(n+1)]
    T = list(chebyshev(n+1))
    mu = [Q(1)]+[Q(0)]*(n+1)
    for i,ci in enumerate(c):
        w = Q((-1)**i,2)*ci
        for j,v in enumerate(T[i]):
            mu[j] -= w*v
        for j,v in enumerate(T[i+1]):
            mu[j] += w*v
    need(mu[0]==0,"spectral normalization at infinity")
    cert = Bernstein()
    cert.finite(mu[1:],Q(0),Q(1),"spectral")
    bands = []
    for lo,hi,k,numerator in row["bands"]:
        need(type(numerator) is int,"integer band weight")
        a,b,w = Q(lo),Q(hi),Q(numerator,den)
        cut = check_geometry(a,b,k,w)
        bands.append((a,b,k,w,cut))
    need(not bands or row.get("refined") is True,"guarded band convention")
    knots = sorted({Q(0),*(2*alpha*t for a,b,_,_,cut in bands for t in (a,b,cut))})
    for left,right in zip(knots,knots[1:]):
        r = (left+right)/(4*alpha)
        weight = sum((w*(k-(cut<=r) if r<a else -(r<b))
                      for a,b,k,w,cut in bands),Q(0))
        panel = p[:]
        if weight:
            degree = 68
            need(right/2<degree+2,"exponential remainder denominator")
            exp = [Q(1,2**j*factorial(j)) for j in range(degree+1)]
            if weight>0:
                # A geometric upper enclosure on the omitted Taylor terms.
                exp.append(Q(1,2**(degree+1)*factorial(degree+1))/
                           (1-right/(2*(degree+2))))
            panel.extend([Q(0)]*max(0,len(exp)+1-len(panel)))
            for j,v in enumerate(exp,1):
                panel[j] -= weight*v/(2*alpha)
        cert.finite(panel,left,right,f"physical band {left}..{right}")
    cert.ray(p,knots[-1],Q(max(1,n)),"physical tail")
    self_term = alpha*sum((2*j+1)*v for j,v in enumerate(c))/2
    moment = sum((-1)**j*(2*j+1)*v for j,v in enumerate(c))
    cap = self_term+2*(PI_HI if moment>=0 else PI_LO)*moment/alpha**2
    cap += sum(Q(k,2)*w for _,_,k,w,_ in bands)
    up = math.ceil(cap*TICK)
    print(f"ACCEPT n={n} alpha={alpha} {len(bands)} bands "
          f"{cert.boxes} Bernstein boxes depth={cert.depth} upper={decimal(up)}",flush=True)
    return up
