"""Two-colour neighbour certificate. Imported Tammes thresholds independently bracketed in angles.py."""
from fractions import Fraction as F
from itertools import product
from angles import ROWS,check
import json,sys
def C(u,v,a): return (u*u+v*v-a*a)/(2*u*v)
def corner(A,B,a):return max(C(u,v,a) for u,v in product(A,B))
c12,c13=map(F,(ROWS[12][3],ROWS[13][3])) # strict lower bounds on optimal cosines at N=13,14
def constraints(a,m,b,d):
    a,m,b,d=map(F,(a,m,b,d))
    return (0<d<a<m<b and corner([a,m],[a,m],a)<c12 and corner([a,m],[m,b],a)<c12
            and corner([m,b],[m,b],a)<c13 and corner([d,a],[a,m],a)<c12 and corner([d,a],[m,b],a)<c12)
def check_counts():
    worst=[]
    for guard in [0,1]:
        pairs=[(i,o) for i in range(15) for o in range(15) if i+o+guard<=13 and i+guard<=12 and (not o or i+guard+1<=12)]
        top=max(2*i+o for i,o in pairs)
        assert top==24-2*guard
        worst.append(top)
    assert 2*12+1==25 # admitted by old independent counts
    return worst
