"""Alternating Machin bounds on pi for the physical objective."""
from fractions import Fraction as Q
from math import ceil

import sys
def pi_bounds():
 def atan(b):
  t=[Q((-1)**h,(2*h+1)*b**(2*h+1)) for h in range(34)];return sum(t),sum(t[:-1])
 l1,h1=atan(5);l2,h2=atan(239)
 return 16*l1-4*h2,16*h1-4*l2
