"""Rational enclosures for the Machin formula for pi."""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from hashlib import sha256
from copy import deepcopy
import json,sys

def need(p,s):
    if not p:raise ValueError(s)
def atanin(x):
    # even #terms -> lower endpoint; next yields upper endpoint
    m=32;v=sum((Q((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(m)),Q())
    return v,v+Q(1,(2*m+1)*x**(2*m+1))
PL=16*atanin(5)[0]-4*atanin(239)[1]
