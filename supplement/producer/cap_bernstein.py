"""Exact Bernstein verification of the cap-polynomial sign."""
import math
checks=mindepth=0
stage="cap polynomial"
def asint(v):
 l=math.lcm(*(x.denominator for x in v))
 return [int(x*l) for x in v]
def berncheck(b,lo,hi):
 global checks,mindepth
 stack=[(asint(b),float(lo),float(hi),0)]
 while stack:
  z,a,c,d=stack.pop();checks+=1;mindepth=max(d,mindepth)
  if min(z)>=0:continue
  if z[0]<0 or z[-1]<0 or d>=55:raise ValueError(f'Bernstein sign failed ({stage}) near [{a:.16g},{c:.16g}] depth={d}')
  left=[z[0]];right=[z[-1]];n=len(z)-1
  while len(z)>1:
    z=[u+v for u,v in zip(z,z[1:])]
    left.append(z[0]);right.append(z[-1])
  left=[v<<(n-j) for j,v in enumerate(left)];right=[v<<(n-j) for j,v in enumerate(right)][::-1]
  m=(a+c)/2;stack.append((left,a,m,d+1));stack.append((right,m,c,d+1))
def shifted(p,l): # p(x+l)
 n=len(p)-1
 return [sum(p[j]*math.comb(j,i)*l**(j-i) for j in range(i,n+1)) for i in range(n+1)]
def finite(p,l,h):
 d=shifted(p,l);n=len(d)-1
 parts=[v*(h-l)**j/math.comb(n,j) for j,v in enumerate(d)]
 berncheck([sum(parts[j]*math.comb(i,j) for j in range(i+1)) for i in range(n+1)],l,h)
