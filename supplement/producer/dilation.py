"""Scaled objective from self, geometric and volume contributions."""
from fractions import Fraction as Q
from math import ceil
from model import rows

import sys
def pieces(j):
 a=Q(j['alpha']);b=Q(j['second_pole']);e=Q(j['second_mass']);c=[Q(x,j['scale']) for x in j['c']];w=[Q(k[-1],j['scale']) for key in ('bands','nested','wide','gram3','four') for k in j.get(key,[])];N=(len(w));rr=rows(j)[:N]
 A=(1-e)*(a*sum((2*i+1)*v for i,v in enumerate(c))/2+sum(v*r[3]/2 for v,r in zip(w,rr)))+e*b/2
 B0=2*((1-e)*sum((-1)**i*(2*i+1)*v for i,v in enumerate(c))/a**2+e/b**2)
 if j.get('eta_extra'):
  e2=(1-e)*Q(j['eta_extra']);q=Q(j['extra_pole']);A+=e2*(q-b)/2;B0+=2*e2*(1/q**2-1/b**2)
 assert A>0 and B0>0
 return A,B0
