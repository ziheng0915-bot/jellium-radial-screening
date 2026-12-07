"""Integer de Casteljau sign test on a closed unit interval."""
from fractions import Fraction as F
from math import comb,lcm,factorial
import json,sys
from pathlib import Path
def need(p,why):
    if not p: raise ValueError(why)
def prove(B,depth=30):
    den=lcm(*(x.denominator for x in B)); I=[int(x*den) for x in B];n=len(I)-1
    def descend(C,k):
        if min(C)>=0:return 1
        need(C[0]>=0 and C[-1]>=0, 'negative Bernstein endpoint')
        need(k>0,'inconclusive subdivision limit')
        # Both children have common denominator relative to parent 2^n.
        left=[C[0]<<n];right=[C[-1]<<n]
        for i in range(1,n+1):
            C=[a+b for a,b in zip(C,C[1:])]
            left.append(C[0]<<(n-i));right.append(C[-1]<<(n-i))
        return descend(left,k-1)+descend(right[::-1],k-1)
    return descend(I,depth)
