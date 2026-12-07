"""Exact ordered guard rows and their local point-count bounds."""
from fractions import Fraction as Q
from math import ceil,comb,factorial
from pathlib import Path
import json
from functools import lru_cache
D=Path(__file__).resolve().parent
def rows(j):
 a=[]
 def add(name,ends,vals,k):a.append((name,tuple(map(Q,ends)),tuple(vals),k))
 for l,h,k,_ in j['bands']:
  l,h=Q(l),Q(h); d=Q(ceil((h-l*l/h)*10000),10000);add('band',[d,l,h],[k,k-1,-1],k)
 for l,m,h,d,_ in j['nested']:add('nested',[d,l,m,h],[24,22,-2,-1],24)
 for l,m,h,d,k,L,_ in j['wide']:
  W=L-k+1;x=k*W;add('wide',[d,l,m,h],[x,x-W,-W,-1],x)
 for l,m,h,b,d,v in j.get('gram3',[]):add('gram3',[d,l,m,h,b],[48,44,-4,-2,-1],48)
 for *pr,w in j.get('four',[]):
  aa,m,h,v,b,d,weight,C,C1=pr;add('four',[d,aa,m,h,v,b],[C,C1,*[-z for z in weight]],C)
 return a
from bisect import bisect_left,bisect_right
