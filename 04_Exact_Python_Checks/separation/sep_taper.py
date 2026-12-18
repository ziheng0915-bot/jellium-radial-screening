"""Independent exact verification: cardinal quadrature with exact quintic weights,
two sine recurrences, interpolation of the regular radial correction and Bernstein
subdivision on every physical spline knot. All proof operations integer/rational."""
import sys,json,hashlib
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from bisect import bisect_right
from math import comb,ceil,factorial
from sep_calc import PI,U
from sep_spectral import jumps,bound,weights,check as uppercheck,cosval,sinval,T
T0=T; D=10**40;V=10**17
def lo(z):return z.numerator//z.denominator
def hi(z):return -((-z.numerator)//z.denominator)
def errsum(freq,coef,start,h,n,cosine=False):
 """returns point sums in D*T units and a uniform rational absolute error.
 |c/2T|<=1 bounds the second-kind Chebyshev factor |U_j|<=j+1."""
 a=[0]*n;ls=sum(abs(c) for c in coef);err=ls*Q(6*n*n+5,T)+Q(len(freq),D)*(1+Q(6*n*n+5,T))
 for k,v in zip(freq,coef):
  if not v or (not k and not cosine):continue
  j=lo(D*v); fun=cosval if cosine else sinval
  w=fun(k*start);b=fun(k*(start+h));c=2*cosval(k*h)
  for i in range(n):a[i]+=j*w;w,b=b,(c*b)//T-w
 return a,err
@lru_cache(None)
def card(n,deg):
 grid=range(1-n//2,1+n//2);v=[]
 for j in grid:
  p=[Q(1)]
  for k in grid:
   if k==j:continue
   row=[Q(0)]*(len(p)+1)
   for i,b in enumerate(p):row[i]-=b*k/(j-k);row[i+1]+=b/(j-k)
   p=row
  v.append([sum((b/(i+l+1) for i,b in enumerate(p)),Q(0)) for l in range(deg+1)])
 return v
def qcoeff(K,d,h,n):
 nc=int(K/h);assert nc*h==K and (K-d)/h==int((K-d)/h)
 A=card(n,5);cs=[Q(0)]*(nc+n-1);start=h*(1-n//2)
 for i in range(nc):
  if i*h<K-d:
   for j,v in enumerate(A):cs[i+j]+=h*v[0]
  else:
   t=(K-h*i)/d;dt=-h/d
   beta=[sum(a*comb(m,b)*t**(m-b)*dt**b for m,a in [(3,10),(4,-15),(5,6)] if m>=b) for b in range(6)]
   for j,v in enumerate(A):cs[i+j]+=h*sum((p*q for p,q in zip(v,beta)),Q(0))
 return [start+h*i for i in range(len(cs))],cs
def parse(f):
 b=json.loads(Path(f).read_text());x=[Q(i,b['radial_scale']) for i in b['knots']];y=[Q(i,b['height_scale']) for i in b['heights']];K=Q(b['K']);d=Q(b['ramp']);ep=Q(b['eps_sinc4']);c,w=zip(*[(Q(k),Q(v)) for k,v in b['atoms']])
 assert all(v>=0 for v in w) and all(q>0 for q in c) and Q(b['lambda'])==1 and 0<d<K and 0<8*ep<min(K-d,min(c)) and x[-1]>0
 return x,y,K,d,ep,list(c),list(w)
def mabs(x,y,m):return sum((abs(u)+abs(v))*(b-a)*b**m/2 for a,b,u,v in zip(x,x[1:],y,y[1:]))
def tail(x,y,K,d,c,w,R):
 m0,m1,m2=(mabs(x,y,i) for i in range(3)); A=sum(a*b for a,b in zip(c,w));B=Q(15,4)/d*(K+m0)+2*(1+m1)+K*m2
 # Int |chi''|=15/(4d); int |chi'|=1; |H^(n)|<=M_n; f(0)=f(K)=f'(K)=0.
 r=Q(R);assert r>=x[-1];p=Q(PI[0],U)
 lb=1-(A/r+B/r**3)/(2*p*p);assert lb>0
 return lb
def qprep(x,y,K,d,c,w,R,kh=Q(1,100),p=32):
 ks,A=qcoeff(K,d,kh,p);J=jumps(x,y)
 sin,er=errsum(x,J,ks[0],kh,len(ks));M=mabs(x,y,0);ma=max(map(abs,ks));X=x[-1]
 # H(k)=int y sin(kx) dx = sum J sin(kx)/k². Division near zero uses oddness at zero itself.
 H=[Q(v,D*T*k*k) if k else Q(0) for k,v in zip(ks,sin)];erH=er/kh**2
 m1=sum((b-a)*((2*a+b)*u+(a+2*b)*v)/6 for a,b,u,v in zip(x,x[1:],y,y[1:]))
 # object: int chi S_y ; H/k derivative order p <= M X^(p+1)/(p+1)
 fac=Q(1,comb(p,p//2)); objcoeff=sum(a*(1+(v/k if k else m1)) for a,v,k in zip(A,H,ks))
 obje=sum(map(abs,A))*erH/kh+K*fac*(kh*X)**p*M*X/(p+1)
 # radial correction integrals: cardinal formula exact up to degree p-1. bound
 # derivatives of (k+H)*sin(kr)/r by (ma+M+1)*(ma+1)*(X+R+1)^p
 qerr=K*fac*(kh*(X+R+1))**p*(ma+M+1)*(ma+1)+sum(map(abs,A))*erH*ma
 coeff=[-a*(k+v) for a,k,v in zip(A,ks,H)]+[a*b for a,b in zip(c,w)]
 return ks+c,coeff,qerr,objcoeff,obje
def restrict(v,t):
 a=t.numerator;b=t.denominator
 if a==0:return [v[0]]*len(v),v
 if a==b:return v,[v[-1]]*len(v)
 l=[v[0]];r=[v[-1]]
 while len(v)>1:
  v=[((b-a)*x+a*y)//b for x,y in zip(v,v[1:])];l.append(v[0]);r.append(v[-1])
 return l,list(reversed(r))
def real(x,y,K,d,c,w,R,ks,coeff,qerr,step=Q(1,80),p=24,target=Q(1,10000000)):
 assert int(R/step)*step==R;groups=int(R/step);n=groups+p-1;rs=step*(1-p//2);M=mabs(x,y,0)
 A,er=errsum(ks,coeff,rs,step,n);at0=sum(k*a for k,a in zip(ks,coeff))
 nerr=hi(V*(er/step+qerr))+2;piL,piH=Q(PI[0],U),Q(PI[1],U)
 z=[lo(V*((Q(v,D*T)/r if r else at0)+2*piL*piL*(1-target))) for i,v in enumerate(A) for r in (rs+step*i,)]
 # sinc integral: |d^p_r sin(kr)/r| <= |k|^(p+1)/(p+1).
 norm=K*(K+M)+sum(a*b for a,b in zip(c,w));km=max(K,max(c))
 ip=hi(V*norm*km*(km*step)**p/((p+1)*comb(p,p//2)))+1
 den,rows=weights(p);ee=[nerr*sum(abs(a) for a in u)+den*ip for u in rows];nn=p-1;leaves=0;dmax=0
 def prove(v,l,r,yl,yr,depth):
  nonlocal leaves,dmax
  # polynomial with Bernstein lower controls v (scaled V), times independent r >=0
  b=[]
  for i in range(p+1):
   cv=(p-i)*l*v[i] if i<p else 0
   if i:cv+=i*r*v[i-1]
   yi=((p-i)*yl+i*yr)/p
   b.append(lo(cv/p)+lo(V*yi*(piL if yi>=0 else piH)/2))
  if min(b)>=0:leaves+=1;dmax=max(dmax,depth);return
  if depth>=20:raise ValueError(('radial failed/unresolved',str(l),str(r),min(b)))
  a,b=restrict(v,Q(1,2));m=(l+r)/2;ym=(yl+yr)/2;prove(a,l,m,yl,ym,depth+1);prove(b,m,r,ym,yr,depth+1)
 def yval(u):
  if u>=x[-1]:return Q(0)
  t=max(0,bisect_right(x,u)-1);return ((x[t+1]-u)*y[t]+(u-x[t])*y[t+1])/(x[t+1]-x[t])
 for i in range(groups):
  vals=z[i:i+p];v=[(sum(a*b for a,b in zip(row,vals))-e)//den for row,e in zip(rows,ee)]
  l=step*i;r=l+step;ia=bisect_right(x,l)
  for knot in x[ia:bisect_right(x,r)]:
   if knot==r:break
   left,v=restrict(v,(knot-l)/(r-l));prove(left,l,knot,yval(l),yval(knot),0);l=knot
  prove(v,l,r,yval(l),yval(r),0)
 return {'r_cells':groups,'spline_subcells':leaves,'max_subdivisions':dmax,'certified_g_min':str(target),'point_error_units':nerr,'interpolation_error_units':ip}
def run(f,mode,claimed='1448091799880'):
 if not __debug__:raise RuntimeError('assertions required')
 claimed=int(claimed)
 x,y,K,d,ep,c,w=parse(f);R=48;pl,ph=[Q(v,U) for v in PI]
 if mode=='spectrum': print('Referee high-frequency result',uppercheck(x,y,K-d,step=Q(1,10),margin=Q(1,50)));return
 if mode in ('all','gate'):
  print('Referee full spectral cone',uppercheck(x,y,K-d,step=Q(1,10),margin=Q(1,50)),flush=True)
  assert all(0<q<K for q in c) and K==40 and d==4, 'unexpected compact band window'
 if mode not in ('radial','objective','all','gate'):raise ValueError('mode')
 print('Referee tail radial lower ticks at',R,lo(tail(x,y,K,d,c,w,R)*10**12),flush=True)
 fq,co,qr,ob,oe=qprep(x,y,K,d,c,w,R+1)
 print('Referee cardinal quadrature',len(fq)-len(c),'nodes; radial error <=',hi(qr*10**16),'e-16; objective integral error <=',hi(oe*10**16),'e-16',flush=True)
 if mode in ('radial','all','gate'): print('Referee finite radial result',real(x,y,K,d,c,w,R,fq,co,qr),flush=True)
 if mode in ('objective','all','gate'):
  base=-sum((b-a)*(u+v)/4 for a,b,u,v in zip(x,x[1:],y,y[1:]));d0=min(K-d,min(c));D0=4*ep;M=mabs(x,y,0)
  # q E[1/(q+t)]-1 <= delta²/[q(q-delta)] <=2delta²/q² for q>=d0>2delta.
  smoothloss=2*D0**2*((1+M/d0)/d0+sum(W/q**2 for q,W in zip(c,w)))/pl
  n=ob-sum(w);lb=base+(n-oe)/(ph if n-oe>=0 else pl)-smoothloss;ub=base+(n+oe)/(pl if n+oe>=0 else ph)
  print('Referee smoothed objective outward ticks',lo(lb*10**12),hi(ub*10**12),'smoothing cost < 1e-32' if smoothloss<Q(1,10**32) else str(smoothloss))
  if mode=='gate':
   assert smoothloss < Q(1,10**32) and lo(lb*10**12)>=claimed,'false claimed smoothed floor'
   print('Referee full radial, spectral, smoothing, neutrality and objective supports',claimed,'witness SHA-256',hashlib.sha256(Path(f).read_bytes()).hexdigest())
if __name__=='__main__':run(*sys.argv[1:])
