"""Continuum proof for the compact spline and quintic spectral taper.
The decimal convolution uses integer coefficients and traps inexact multiplication."""
from sep_kernels import *
from math import comb, factorial
from decimal import Decimal,localcontext,Inexact,ROUND_FLOOR
from bisect import bisect_right
import json,sys,time
from pathlib import Path
D=10**40; V=10**22
def need(b,msg):
 if not b:raise ValueError(msg)
def roundq(q,F=D):return q.numerator*F//q.denominator
def gauss(z):
 s,c=phase(z);need(max(s[1]-s[0],c[1]-c[0])*D<=S,"phase precision");return c[0]*D//S,s[0]*D//S
def cmul(u,v):a,b=u;c,d=v;return (a*c-b*d)//D,(a*d+b*c)//D
def line(n,t,h):
 # uniform trig: error in complex norm <=10*(n+1)/D, if 20n < D.
 need(20*(n+1)**2<D,"phase line range");v=gauss(t);w=gauss(h)
 for _ in range(n):yield v;v=cmul(v,w)
def chirp(n,z):
 # exp(i*z*j^2): repeated rotation of a repeatedly rotated phase.
 need(20*(n+1)**2<D,"quadratic phase range");u=(D,0);v=gauss(z);w=gauss(2*z)
 for j in range(n):yield u;u=cmul(u,v);v=cmul(v,w)
def conv(x,y):
 """Exact discrete convolution, via carry-free base-10 chunks; no floats."""
 a,b=-min(x),-min(y);xx=[z+a for z in x];yy=[z+b for z in y]
 # All shifted coefficients nonnegative; base exceeds each product coefficient.
 k=max(2,len(str(min(len(x),len(y))*max(xx)*max(yy)))+1)
 n=len(x)+len(y)-1
 fmt='{:0'+str(k)+'d}'
 A=''.join(map(fmt.format,reversed(xx)));B=''.join(map(fmt.format,reversed(yy)))
 with localcontext() as c:
  c.prec=(n+1)*k;c.Emax=999999999;c.traps[Inexact]=True
  out=format(Decimal(A)*Decimal(B),'f').zfill(n*k)
 vx=[0];vy=[0]
 for j in x:vx.append(vx[-1]+j)
 for j in y:vy.append(vy[-1]+j)
 vals=[]
 for i in range(n):
  j=max(0,i+1-len(y));l=min(i+1,len(x))
  t=int(out[(n-i-1)*k:(n-i)*k]);vals.append(t-b*(vx[l]-vx[j])-a*(vy[i-j+1]-vy[i-l+1])-(l-j)*a*b)
 return vals
def sin_grid(co,step,nh,hr):
 # e^(i j k z)=chirp(j)chirp(k) conjugate(chirp(j-k)), z=step*hr.
 n=len(co);N=max(n,nh)
 cc=list(chirp(N,step*hr/2));a=[u*c//D for (u,v),c in zip(cc,co)];b=[v*c//D for (u,v),c in zip(cc,co)]
 r=[cc[abs(i)][0] for i in range(1-n,nh)]
 s=[-cc[abs(i)][1] for i in range(1-n,nh)]
 ac=conv(a,r);bs=conv(b,s);cross=conv([u+v for u,v in zip(a,b)],[u+v for u,v in zip(r,s)])
 return [((ac[j+n-1]-bs[j+n-1])*cc[j][1]+(cross[j+n-1]-ac[j+n-1]-bs[j+n-1])*cc[j][0])//D**2 for j in range(nh)]
def nc(m):
 out=[]
 for j in range(m+1):
  co=[Q(1)]
  for i in range(m+1):
   if i!=j:co=[-i*c+a for c,a in zip(co+[0],[0]+co)]
  out.append(sum(c*Q(m**i,i+1) for i,c in enumerate(co))/((-1)**(m-j)*factorial(j)*factorial(m-j)))
 need(sum(out)==1,'quadrature normalization')
 return out
def jumpmesh(x,y,step,n):
 """Approx k*(S(k)-1)=integral y sin, on k=j*step. Uniform trig updates by knot."""
 need(20*(n+1)**2<D,"phase mesh range");t=time.monotonic(); slopes=[Q(0)]+[(b-a)/(v-u) for u,v,a,b in zip(x,x[1:],y,y[1:])]+[Q(0)]
 jj=[a-b for a,b in zip(slopes,slopes[1:])] # LEFT minus RIGHT; transform = sum j sin / k².
 J=sum(map(abs,jj));out=[0]*(n+1)
 for p,j in zip(x,jj):
  if not p or not j:continue
  a=roundq(j);c,s=D,0;u,v=gauss(p*step)
  for i in range(1,n+1):
   c,s=(c*u-s*v)//D,(s*u+c*v)//D
   out[i]+=a*s
 den=step.denominator**2;num=step.numerator**2
 for i in range(1,n+1):out[i]=out[i]*den//(D*num*i*i)
 err=(20*(n+1)*(J+len(x))+len(x))/(D*step**2)+Q(2,D)
 print('sine transform mesh',n,'error <',float(err),'seconds',round(time.monotonic()-t,2),flush=True)
 return out,err
def poly_mat(m,offset):
 # Rows (m+1 Bernstein coeffs of interpolant on [0,1]); nodes j-offset.
 cols=[]
 for j in range(m+1):
  c=[Q(1)];d=1
  for i in range(m+1):
   if i!=j:c=[-(i-offset)*a+b for a,b in zip(c+[0],[0]+c)];d*=j-i
  cols.append([sum(c[k]*Q(comb(i,k),comb(m,k)) for k in range(i+1))/d for i in range(m+1)])
 rows=list(zip(*cols));from math import lcm
 den=lcm(*(q.denominator for row in rows for q in row))
 A=[[int(q*den) for q in row] for row in rows];amp=max(sum(abs(q) for q in row) for row in rows)
 return A,den,amp
def coeffs(z,A,den):return [sum(a*q for a,q in zip(row,z))//den for row in A] # lower
def split(c,t):
 l=[];r=[];u=t.numerator;v=t.denominator
 while len(c)>1:
  l.append(c[0]);r.append(c[-1]);c=[((v-u)*a+u*b)//v for a,b in zip(c,c[1:])]
 return l+c,c+r[::-1]
def pos(c,d=0):
 if min(c)>=0:return 1
 need(c[0]>=0 and c[-1]>=0 and d<20,'real cone negative or unresolved')
 l,r=split(c,Q(1,2));return pos(l,d+1)+pos(r,d+1)
def run(path,mode='all',claim=None):
 d=json.loads(Path(path).read_text(),parse_float=str)
 x=[Q(v,d['radial_scale']) for v in d['knots']];y=[Q(v,d['height_scale']) for v in d['heights']]
 K=Q(d['K']);ramp=Q(d['ramp']);at=[tuple(map(Q,z)) for z in d['atoms']]
 ep=Q(d['eps_sinc4']);L=4*ep;lam=Q(d['lambda']);Dlt=Q(d.get('deficit_allowance','0'))
 need(x[0]==0 and y[0]==y[-1]==0 and x==sorted(set(x)) and len(x)==len(y),'invalid compact spline')
 need(K>ramp>0 and 0<L<K-ramp and all(L<k<=K and w>=0 for k,w in at),'bad spectral gap or weights')
 need(0<lam<=1 and lam**3*(1+Dlt)<=1 and Dlt>=0,'dilation does not repair deficit')
 Y=sum((b-a)*(abs(f)+abs(g))/2 for a,b,f,g in zip(x,x[1:],y,y[1:]))
 X=x[-1];B=sum(a*w for a,w in at);W=sum(w for a,w in at)
 TV=2*K+Y+K*X*Y
 # Fast rigorous rejection screens. A failed screen is not a sampled lower bound.
 slopes=[Q(0)]+[(v-u)/(b-a) for a,b,u,v in zip(x,x[1:],y,y[1:])]+[Q(0)]
 for k in (K,K+1,2*K):
  z=(0,0)
  for r,u,v in zip(x,slopes,slopes[1:]):
   z=add(z,scalar(phase(k*r)[0],u-v))
  need(Q(z[1],S)+k**3>=0,'proved negative high-band point')
 # At r=1 (the check is general even if no knot sits there).
 idx=bisect_right(x,Q(1))-1
 y1=Q(0) if idx<0 or idx>=len(x)-1 else y[idx]+(y[idx+1]-y[idx])*(1-x[idx])/(x[idx+1]-x[idx])
 atom_hi=sum(w*k*Q(phase(k)[0][1],S) for k,w in at)
 need(2*PU**2*(1+Dlt)+(PU if y1>=0 else PL)*y1/2+atom_hi+K*(K+Y)>=0,'proved negative real-space point')
 T=ceil(X.numerator,X.denominator)
 while 2*PL**2*T*T<=B*T+TV:T+=1
 print('whole real tail R=',T,'physical Y L1 upper',float(Y),'atoms first moment',float(B),'BV',float(TV),flush=True)
 def chi(k):
  if k<=K-ramp:return Q(1)
  t=(K-k)/ramp;return t**3*(10-15*t+6*t*t)
 if mode in ('all','spectral'):
  # H(k)=k+int y sin. H >= k-Y at high k. On finite band interpolate uniform mesh.
  h=Q(1,8);a=(K-ramp)/h;N=ceil(Y.numerator,Y.denominator)*8
  need(a.denominator==1,'grid spectral start');a=int(a);N=max(N,a)
  m=10;offset=5; A,den,amp=poly_mat(m,offset);vv,eta=jumpmesh(x,y,h,N+m+1)
  vv=[roundq(Q(i)*h+Q(z,D),V) for i,z in enumerate(vv)]
  # product bound on each panel coordinates nodes -5..5 <= (m+1)! (safe).
  rem=Y*(X*h)**(m+1)*factorial(6)**2/factorial(m+1) # max product ≤6!² on [0,1].
  loss=ceil((eta+Q(1,V)).numerator*V*(amp.numerator),(eta+Q(1,V)).denominator*amp.denominator)+ceil(rem.numerator*V,rem.denominator)+1
  lo=min(min(coeffs(vv[i-offset:i-offset+m+1],A,den))-loss for i in range(a,N)) if a<N else 1
  need(lo>0,'negative/unresolved high-band compact range')
  print('SPECTRAL PASS all k; finite H minimum Bernstein floor',lo,'/',V,'end',N*h,flush=True)
  if mode=='spectral':return
 # Whole CBC compact quadrature.
 h=Q(1,1024);m=32;w=m*h;rule=nc(m);norm=sum(map(abs,rule))
 need((K/w).denominator==(ramp/w).denominator==1,'unaligned window quadrature')
 N=int(K/h);F,errF=jumpmesh(x,y,h,N)
 # Numerical band Q(r)=-int chi(k)(k+F(k))*sin(kr) dk. abs coeff error in Q ≤ Ea.
 co=[0]*(N+1);obj=Q(0)
 m1=sum((b-a)*((2*a+b)*u+(a+2*b)*v)/6 for a,b,u,v in zip(x,x[1:],y,y[1:]))
 ws=[Q(0)]*(N+1)
 for i in range(0,N,m):
  for j,rr in enumerate(rule):ws[i+j]+=w*rr
 for i in range(N+1):
  k=i*h;weight=ws[i]*chi(k)
  co[i]=roundq(-weight*(k+Q(F[i],D)))
  obj+=weight*(1+(Q(F[i],D)/k if i else m1))
 # Taylor polynomial for e^(ick) over each panel, |c| ≤ X+T+radial interpolation pad.
 # Approximate Q(r)/r = −int chi*k*(k + int y sin(kx))* int_0^1 cos(krz) dz.
 # chi degree<=5; k² polynomial => remaining degree m−7; error bounded by z^(m−6)/(m−6)!.
 hr=Q(1,128);U=int(T/hr)+9;z=(X+U*hr)*w/2;p=m-6
 EQ=(1+norm)*K*(K**2+K*Y)*z**p/factorial(p)
 # S(k)=1+int x*y int_0^1 cos(kxz) dz. Smooth objective low integral.
 Eobj=(1+norm)*K*X*Y*(X*w/2)**(m-4)/factorial(m-4)+K*norm*errF/h
 # Infinite signed-smearing correction. High base S<=1+Y/k. For k≥K−ramp the continuous S≥0 has bound H; atoms are separated.
 G=K-ramp; H=1+Y/G;lossSmooth=sum(a*L**2/(q*q-L*L) for q,a in at)+H*L**2/G/(1-(L/G)**2)
 base= -sum((b-a)*(u+v)/4 for a,b,u,v in zip(x,x[1:],y,y[1:]))
 Obj=(obj-W-Eobj-lossSmooth)
 outf=lam*(base+(Obj/(PU if Obj>=0 else PL)))
 ticks=outf*10**12//1
 print('OBJECTIVE lower ticks',ticks,'smoothing cost <',float(lossSmooth),'quad objective err',float(Eobj),flush=True)
 if claim is not None:need(ticks>=claim,'unsupported objective-floor ticks')
 if mode=='objective':return ticks
 # q(r)/r band evaluations using positive/negative frequency chirps; origin limit is exact on the quadrature rule.
 q=sin_grid(co,h,U+1,hr)
 origin=sum(Q(z,D)*i*h for i,z in enumerate(co))
 vals=[origin]+[Q(v,D)/(i*hr) for i,v in enumerate(q[1:],1)]
 # 20(N+U)^2/D bounds each chirp in complex norm; sum of three chirp errors plus coefficient/multiply rounding.
 Ea=(K*norm*errF+Q(4*(N+1),D)+Q(100*(N+U+3)**2,D)*(1+sum(abs(q) for q in co)/Q(D)))
 sampleError=EQ+Ea/hr +K*(K*norm*errF+Q(2*(N+1),D)) # covers origin too
 for k,a in at:
  vals[0]+=a*k*k
  for i,(_,v) in enumerate(line(U+1,Q(0),k*hr)):
   if i:vals[i]+=Q(v,D)*a*k/(i*hr)
 sampleError+=B*Q(20*(U+1),D*hr)
 # Error in interpolation of q(r)/r before adding spline. At m+1 derivative Lipschitz bound follows from angular cos(kru).
 vals=[roundq(q+2*PL**2*(1+Dlt),V) for q in vals]
 n=14;offset=7;A,den,amp=poly_mat(n,offset)
 Uabs=K*K*(K+Y)+sum(a*k*k for k,a in at);ir=Uabs*(K*hr)**(n+1)*factorial(8)**2/factorial(n+1)
 errs=ir+amp*(sampleError+Q(1,V))
 need(errs<1,'quadrature/interpolation bounds too wide: '+str(float(errs)))
 E=ceil(errs.numerator*V,errs.denominator)+2
 print('real normalized uniform enclosure loss',float(errs),'sample',float(sampleError),'interp',float(ir),flush=True)
 leaves=0
 # Even smooth q/r: mirror negative grid nodes near the origin.
 for i in range(int(T/hr)):
  lo=i*hr;hi=lo+hr
  c=[v-E for v in coeffs([vals[abs(j)] for j in range(i-offset,i-offset+n+1)],A,den)]
  start=bisect_right(x,lo);j=start;prev=lo
  while j<len(x) and x[j]<hi:j+=1
  for end in x[start:j]+[hi]:
   if end<hi:Lc,Rc=split(c,(end-prev)/(hi-prev))
   else:Lc=c;Rc=c
   def yy(r):
    z=bisect_right(x,r)-1
    if z<0 or z>=len(x)-1:return Q(0)
    return y[z]+(r-x[z])*(y[z+1]-y[z])/(x[z+1]-x[z])
   f,g=yy(prev),yy(end);v0=f*(PL if f>=0 else PU)/2;v1=g*(PL if g>=0 else PU)/2
   poly=[]
   for t in range(n+2):
    a=Q(t,n+1);u=(1-a)*prev*(Lc[t] if t<=n else 0)+a*end*(Lc[t-1] if t else 0)+V*((1-a)*v0+a*v1)
    poly.append(u//1)
   try:leaves+=pos(poly)
   except ValueError as ex:raise ValueError(f'g failure on [{prev},{end}]; endpoints {float(Q(poly[0],V))},{float(Q(poly[-1],V))}') from ex
   prev=end;c=Rc
 print('RADIAL PASS normalized finite knot panels/leaves',leaves,'all r; lambda',lam,'threshold ticks',ticks,flush=True)
 print('PRODUCER CERTIFIED ticks',ticks,'common claim',claim,flush=True)
 return ticks
if __name__=='__main__':run(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else 'all',int(sys.argv[3]) if len(sys.argv)>3 else None)
