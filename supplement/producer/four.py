"""Exact four-colour star inequalities from angular envelopes and elementary Ramsey bounds."""
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from extended_geometry import S,certify
from geometry import corner
from gram import rank4

import json
from pathlib import Path
P=Path(__file__).resolve().parent
def shape(points):
 # four shells, one optional guard with pair separations >=a.
 a,m,n,h,b,d=points;assert 0<d<a<m<n<h<b
 return [(a,m),(m,n),(n,h),(h,b),(d,a)]
def graph(points):
 A=shape(points); a=points[0]
 g=[[corner(p,q,a) for q in A] for p in A]
 # guard may be present only once. Every unguarded pair has dot <= S16.
 assert all(g[i][j]<=S[16] for i in range(5) for j in range(5) if i+j!=8)
 return g
def allmask(m):return [i for i in range(5) if m>>i&1]
def rows4(points):
 g=graph(points);rules=[]
 for k in [12,13,15,16]:
  # Every four residual directions have a pair with inner product < S[k]:
  # otherwise 4x4 Gram matrix with diag 1 and offdiag in [S[k],S[16]]
  # would be positive definite. Thus a graph with good edges contains no
  # independent 4-set. R(3,4)<=10 via R(3,3)<=6 and R(2,4)=4.
  if k<16:assert rank4(k,16)>0
  for m in range(32):
   core=allmask(m)
   if any(g[i][j]>=S[k] for i in core for j in core if i+j!=8): continue
   tail=[i for i in range(5) if i not in core and all(g[j][i]<S[k] for j in core)]
   rules.append((k,core,tail))
 return rules
@lru_cache(None)
def states(points):
 rs=rows4(points)
 totals=[(i,j,k,l,s) for s in (0,1) for i in range(17) for j in range(17-i) for k in range(17-i-j) for l in range(17-i-j-k) if i+j+k+l+s<=16]
 for cap,c,t in rs:
  def valid(ns):
   K=sum(ns[v] for v in t)
   return sum(ns[v] for v in c)+(K>0)+(K>=4)+(K>=10)<=cap
  totals=[v for v in totals if valid(v)]
 return totals
def constant(points,w):
 ss=states(tuple(points));return tuple(max(sum(a*b for a,b in zip(w,nn)) for nn in ss if nn[-1]==s) for s in (0,1))
def proof(points,w,expected=None):
 points=tuple(map(F,points));w=tuple(map(int,w));C,C1=constant(points,w)
 certify(15);certify(16)
 assert C>=C1 and all(v>0 for v in w)
 if expected is not None: assert [C,C1]==expected,'unsafe weighted star count'
 return C,C1
