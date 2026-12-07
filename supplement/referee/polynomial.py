"""Chebyshev coefficients and exact Bernstein tests in projective coordinates."""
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
