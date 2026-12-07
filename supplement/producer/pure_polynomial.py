"""Stdlib: strict positive fixed-screen Fourier price for every finite k.
Pure n=72, alpha=28 reference witness. Different witnesses may have exact zeros.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import comb,lcm,gcd
import json,hashlib,sys
P=Path(__file__).resolve().parent
def polynomial(p):
 n=p['n']; D=p['scale']; c=p['c']
 assert n==72 and D>0 and sum(c)==D and not p['bands']
 mu=[2*D]+[0]*(n+1); tr=[1];ntr=[-1,2]
 for j,C in enumerate(c):
  for i,v in enumerate(tr):mu[i]-=(-1)**j*C*v
  for i,v in enumerate(ntr):mu[i]+=(-1)**j*C*v
  row=[0]*(len(ntr)+1)
  for i,v in enumerate(ntr):row[i]-=2*v;row[i+1]+=4*v
  for i,v in enumerate(tr):row[i]-=v
  tr,ntr=ntr,row
 assert mu[0]==0 and sum(mu)==2*D
 return mu,2*D
def bern(poly,l,r):
 n=len(poly)-1
 # homogeneous Horner for p(l(1-u)+ru)
 den=lcm(l.denominator,r.denominator);a=int(l*den);b=int(r*den)
 row=[poly[-1]]
 for j in range(1,n+1):
  z=poly[n-j]*den**j
  row=[v*a+w*b+z*comb(j,k) for k,(v,w) in enumerate(zip(row+[0],[0]+row))]
 return [Q(v,den**n*comb(n,i)) for i,v in enumerate(row)]
def sign(row,lo,witness=None):
 n=len(row)-1
 den=lcm(lo.denominator,*(x.denominator for x in row))
 stack=[([int((x-lo)*den) for x in row],0,0)];leaves=depth=0
 while stack:
  y,d,i=stack.pop()
  if min(y)>0: leaves+=1;depth=max(depth,d);continue
  if min(y[0],y[-1])<=0:
   if witness is not None:witness.append(Q(i+(y[0]>0),2**d))
   return False,leaves,depth
  assert d<=100
  L=[];R=[]
  for k in range(n+1):
   L.append(y[0]<<(n-k));R.append(y[-1]<<(n-k))
   y=[a+b for a,b in zip(y,y[1:])]
  for k,xx in enumerate((L,R[::-1])):
   common=gcd(*xx);stack.append(([v//common for v in xx],d+1,2*i+k))
 return True,leaves,depth
