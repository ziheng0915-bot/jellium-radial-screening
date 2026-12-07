"""Construct the base Fourier polynomial from the unmodified coefficients."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb
import json,sys,hashlib
from polynomial import chebyshev, Bernstein
p=Path(__file__).resolve().parent
def coefficients():
 f=p.parent/'data/pure_base.json'
 assert hashlib.sha256(f.read_bytes()).hexdigest()=='b63a42ad59fa61e31aa93d28d39415a4890756287598ad4f875b239deb537c30'
 j=json.loads(f.read_bytes())
 assert j['bands']==[] and sum(j['c'])==j['scale']
 T=list(chebyshev(j['n']+1));M=[Q(1)]+[Q()]*(j['n']+1)
 for i,c in enumerate(j['c']):
  u=Q((-1)**i*c,2*j['scale'])
  for n,a in enumerate(T[i]):M[n]-=u*a
  for n,a in enumerate(T[i+1]):M[n]+=u*a
 assert M[0]==0
 return Q(j['alpha']),M
