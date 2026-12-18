"""Exact full upper-band spectral check, distinctly from midpoint pointwise derivatives.
A rounded Chebyshev recurrence evaluates uniformly spaced sine sums. Certification
interpolates k*S, not k^3*S: derivatives of k*S involve y, not large slope jumps.
16-point equally spaced Lagrange controls in Bernstein basis cover every interval.
"""
from fractions import Fraction as Q
from math import ceil,comb,factorial,lcm
from functools import lru_cache
from sep_calc import trig,enc,U
import json
T=10**45;C=10**24;V=10**14;P=16
@lru_cache(maxsize=None)
def weights(p=P):
 m=p-1; rr=list(range(1-p//2,1+p//2)); w=[]
 for j in rr:
  poly=[Q(1)]
  for i in rr:
   if i==j:continue
   q=[Q(0)]*(len(poly)+1)
   for n,v in enumerate(poly):q[n]-=v*i/(j-i);q[n+1]+=v/(j-i)
   poly=q
  w.append([sum(poly[t]*Q(comb(n,t),comb(m,t)) for t in range(n+1)) for n in range(p)])
 v=list(zip(*w));den=lcm(*(a.denominator for row in v for a in row))
 return den,[[int(a*den) for a in row] for row in v]
def fhit(v):return v.numerator//v.denominator
def fint(v):return -((-v.numerator)//v.denominator)
def sinval(a): # a rational radian, absolute accuracy <=2/T
 z=trig(a)[0];assert (z[1]-z[0])*T<U
 return z[0]*T//U
def cosval(a):
 z=trig(a)[1];assert (z[1]-z[0])*T<U
 return max(-T,min(T,z[0]*T//U))
def bound(x,y):
 return sum((abs(u)+abs(v))*(b-a)/2 for a,b,u,v in zip(x,x[1:],y,y[1:]))
def jumps(x,y):
 assert len(x)==len(y)>=2 and x[0]==0 and y[0]==0 and y[-1]==0 and all(a<b for a,b in zip(x,x[1:]))
 s=[(v-u)/(b-a) for a,b,u,v in zip(x,x[1:],y,y[1:])]
 return [-s[0]]+[a-b for a,b in zip(s,s[1:])]+[s[-1]]
def check(x,y,K,step=Q(1,64),margin=Q(0),stop=None):
 x=list(map(Q,x));y=list(map(Q,y));K=Q(K);step=Q(step);margin=Q(margin);assert 0<=margin<1
 js=jumps(x,y);mass=bound(x,y)
 # tail k*S>=k-mass; also slope jumps imply k^3*S>=k^3 - sum|J|.
 tail=fint(mass/(1-margin))
 while tail>1 and Q((tail-1)**3)*(1-margin)>=sum(abs(j) for j in js):tail-=1
 if stop is not None:
  tail=Q(stop);assert tail>K,'stop must exceed K'
 else:tail=max(K+step,tail)
 ncell=fint((tail-K)/step);assert ncell>0,'empty spectral check';p=P
 n=ncell+p-1;start=K-step*(p//2-1);assert start>0
 res=[0]*n;sumabs=sum(abs(z) for z in js)
 for xi,j in zip(x,js):
  if not j or not xi:continue
  J=fhit(j*C);a=sinval(xi*start);b=sinval(xi*(start+step));c=cosval(xi*step)*2
  # Exact sine recurrence defect <=5/T since |sin|<=1. |U_m(c/2T)|<=m+1.
  # Unrolled local errors <=(6*n*n+5)/T incl initial error and starting pair.
  for i in range(n):
   res[i]+=J*a;a,b=b,(c*b)//T-a
 err=sumabs*Q(6*n*n+5,T)+Q(len(js),C)*(1+Q(6*n*n+5,T))
 mids=[];eb=fint(err*V/start**2)+1
 for i,z in enumerate(res):
  k=start+step*i;mids.append(fhit((k*(1-margin)+Q(z,T*C)/k**2)*V))
 den,ws=weights();radius=fint(mass*Q((factorial(p//2))**2,factorial(p))*(step*x[-1])**p*V)+1
 minlower=10**23;fails=[]
 for i in range(ncell):
  ts=mids[i:i+p]
  for row in ws:
   ww=sum(a*b for a,b in zip(row,ts))-eb*sum(abs(a) for a in row)-den*radius
   minlower=min(minlower,ww//den)
   if ww<0:fails.append(i);break
 if fails:raise ValueError(('spectral unresolved',len(fails),K+fails[0]*step,'min control',minlower))
 return dict(K=str(K),tail=str(K+ncell*step),partial=(stop is not None),cells=ncell,margin=str(margin),lower_kS_minus_margin_k=str(Q(minlower,V)),mass=str(float(mass)),point_err_units=eb,interp_err_units=radius)
