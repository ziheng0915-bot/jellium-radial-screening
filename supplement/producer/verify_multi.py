"""Exact alternative tail for slow-pole witness; all original geometry and Fourier gates unchanged.
Subdivide the halfline, lower-bound the exponential at each left endpoint before
expanding its residual factor; this handles a positive exponential above a negative leading coefficient.
"""
from fractions import Fraction as Q
from math import factorial
import sys,json,math
import verify_multi_inner as v
from pathlib import Path
def exp_lower(z):
 # e^z > (sum to 23 of (z/1024)^i/i!)^1024 by nonnegative terms; round down after each square
 assert z>=0;u=z/1024;t=S=Q(1)
 for h in range(1,24):
  t*=u/h; S+=t
 den=10**48
 for i in range(10):S=Q((S*S*den).__floor__(),den)
 return S
def call(j):
 a=Q(j['alpha']);b=Q(j['second_pole']);e=Q(j['second_mass']);eta=e/(1-e);m=j['n'];t=(1-b/a)/2;orig=v.tail;eta2=Q(j['eta_extra']);b2=Q(j['extra_pole']);t2=(1-b2/a)/2;eta-=eta2
 def tail(pp,l,scale):
  p=[q-(eta*t**h+eta2*t2**h)/factorial(h) for h,q in enumerate(pp)];kn=[l]+[2*a*Q(r) for r in (2,3,4,5,6,7,8,9,10,12,14,16,20) if 2*a*r>l]
  for i,x in enumerate(kn):
   v.stage='improved actual radial tail left '+str(x/(2*a));raw=v.shifted(p,x);M=m+1
   raw+=[Q(0)]*(M+1-len(raw));z=eta*exp_lower(t*x);z2=eta2*exp_lower(t2*x)
   for h in range(M+1):
    raw[h]+=z+z2;z*=t/(h+1);z2*=t2/(h+1)
   if i+1<len(kn): v.finite(raw,Q(0),kn[i+1]-x)
   else: orig(raw,Q(0),scale)
 v.tail=tail
 try:return v.verify(j,False)
 finally:v.tail=orig
