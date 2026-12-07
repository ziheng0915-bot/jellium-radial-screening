"""Closed-ray check for a Laguerre--Yukawa screen with geometric guards."""
import sys,json,math
from pathlib import Path
from fractions import Fraction as Q
def need(ok,msg):
 if not ok: raise ValueError(msg)
def chebs(n): # T_j(2t-1) in ascending powers of t
 a=[1];b=[-1,2];yield a
 for j in range(n):
  yield b
  d=[0]*(len(b)+1)
  for i,v in enumerate(b):d[i]-=2*v;d[i+1]+=4*v
  for i,v in enumerate(a):d[i]-=v
  a,b=b,d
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
 # Homogeneous Horner power coefficients, no intermediate Fraction sums.
 n=len(p)-1;raw=asint(p);den=math.lcm(l.denominator,h.denominator)
 A=int(l*den);B=int(h*den);w=[raw[-1]];power=1
 for j in range(1,n+1):
  power*=den;u=raw[-j-1]*power
  w=[A*x+B*y+u*math.comb(j,i) for i,(x,y) in enumerate(zip(w+[0],[0]+w))]
 berncheck([Q(v,math.comb(n,i)) for i,v in enumerate(w)],l,h)
def tail(p,l,scale):
 d=shifted(p,l);n=len(d)-1
 # x=l+scale*t/(1-t), sign equivalent incl endpoint at infinity.
 berncheck([c*scale**i/math.comb(n,i) for i,c in enumerate(d)],0,1)
def ataninv(q):
 # enough for a strict 40-digit pair of pi endpoints
 terms=[Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(34)]
 return sum(terms),sum(terms[:-1])
def verify(j,neg):
 global checks,mindepth,stage
 checks=mindepth=0;stage='spectral'
 n=j['n'];a=Q(j['alpha'])
 ep,sl=map(Q,(j['second_mass'],j['second_pole']))
 need(0<ep<1 and 0<sl<a and not j.get('triple'), 'two-scale domain')
 eta=ep/(1-ep);be=(sl/a)**2;eta2=Q(j['eta_extra']);sl2=Q(j['extra_pole']);be2=(sl2/a)**2;eta-=eta2;need(eta>0 and eta2>0 and 0<sl<sl2<a,'two slow poles positive and ordered')
 den=j['scale'];c=[Q(i,den) for i in j['c']]
 if neg:c[-1]=-((-1)**n)*abs(c[-1] or Q(1,1000));c[0]+=1-sum(c)
 need(den>0 and a>0 and len(c)==n+1 and sum(c)==1,'normalization')
 # Physical polynomial P(x) with x=2ar.
 p=[sum(c[j]*math.comb(j,h)*(-1)**h for j in range(h,n+1))/math.factorial(h) for h in range(n+1)]
 # Factor out (1-ep)e^{-ar}. e^{(a-sl)r} >= positive Taylor on the whole ray.
 Pdeg=n
 if len(p)<=Pdeg:p.extend([Q(0)]*(Pdeg+1-len(p)))
 for h in range(Pdeg+1):p[h]+=(eta*((1-sl/a)/2)**h+eta2*((1-sl2/a)/2)**h)/math.factorial(h)
 # Polynomial spectral F(t) = mu(k) on t=(1+cos(2atan(k/a)))/2.
 T=list(chebs(n+1));u=[Q(1)]+[Q(0)]*(n+1)
 for i,cc in enumerate(c):
  w=Q((-1)**i,2)*cc
  for e,v in enumerate(T[i]):u[e]-=w*v
  for e,v in enumerate(T[i+1]):u[e]+=w*v
 need(u[0]==0,'spectral infinity endpoint exact');v=u[1:];t=v+[Q(0)]
 for h,z in enumerate(v):t[h+1]+=(be-1)*z
 t[0]+=eta*be
 t2=t+[Q(0)]
 for h,z in enumerate(t):t2[h+1]+=(be2-1)*z
 t2[0]+=eta2*be2;t2[1]+=eta2*be2*(be-1);t=t2
 finite(t,Q(0),Q(1))
 bands=[(Q(l),Q(h),k,Q(v,den)) for l,h,k,v in j['bands']]
 for l,h,k,w in bands:
  need(l>0 and w>=0 and l<h and (k in (12,13)) and h<= l*({12:Q('1.04557272'),13:Q('1.07082131')}[k]),'band outside imported Tammes hypotheses')
 from angles import check as check_ratio
 for kk,qq in ((12,'1.04557272'),(13,'1.07082131')):check_ratio(kk,Q(qq))
 from geometry import constraints,check_counts
 check_counts()
 nested=[(Q(l),Q(m),Q(h),Q(d),Q(v,den)) for l,m,h,d,v in j.get('nested',[])]
 for l,m,h,d,v in nested:need(v>=0 and constraints(l,m,h,d),'mixed angle or guard corner')
 from extended_geometry import tests,certify
 wide=[(Q(l),Q(m),Q(h),Q(d),K,L,Q(v,den)) for l,m,h,d,K,L,v in j.get("wide",[])]
 for l,m,h,d,K,L,v in wide:
  need(K in (12,13) and L in (15,16) and v>=0 and tests(l,m,h,d,K,L),"wide mixed corner")
  certify(L)
 from gram import rank4,verify as gram_counts
 from triple import check as check3
 triples=[(*map(Q,row[:-1]),Q(row[-1],den)) for row in j.get('gram3',[])]
 if triples:
  gram_counts();certify(15)
  for aa,mm,hh,bb,dd,vv in triples:
   need(vv>=0,'negative triple');check3(aa,mm,hh,bb,dd)
 quads=[]
 from four import proof
 for aa,mm,hh,tt,bb,dd,weights,C,C1,w in j.get('four',[]):
  pts=tuple(map(Q,[aa,mm,hh,tt,bb,dd]));need(w>=0,'negative four weight');proof(pts,weights,[C,C1])
  quads.append((pts,weights,C,C1,Q(w,den)))
 refined=j.get('refined',False)
 inner=lambda l,h: Q(math.ceil((h-l*l/h)*10000),10000)
 knots=sorted({Q(0),*(x for l,h,k,w in bands for x in ([2*a*l,2*a*h,2*a*inner(l,h)] if refined else [2*a*l,2*a*h]))})
 knots=sorted(set(knots).union(*(set(2*a*t for t in (l,m,h,d)) for l,m,h,d,v in nested)))
 knots=sorted(set(knots).union(*(set(2*a*t for t in (l,m,h,d)) for l,m,h,d,K,L,v in wide)))
 knots=sorted(set(knots).union(*(set(2*a*t for t in (ll,mm,hh,bb,dd)) for ll,mm,hh,bb,dd,v in triples)))
 knots=sorted(set(knots)|{2*a*v for pts,_,_,_,_ in quads for v in pts})
 for l,h in zip(knots,knots[1:]):
  stage=f'physical band {l}..{h}'
  r=(l+h)/(4*a);w=sum((wt*((k if r<aa else -1 if r<bb else 0)-(1 if refined and inner(aa,bb)<=r<aa else 0)) for aa,bb,k,wt in bands),Q(0))
  w+=sum((v*(24 if r<d else 22 if r<l else -2 if r<m else -1 if r<h else 0) for l,m,h,d,v in nested),Q(0))
  for ll,mm,hh,dd,kk,LL,vv in wide:
   W=LL-kk+1;X=kk*W
   w+=vv*(X if r<dd else X-W if r<ll else -W if r<mm else -1 if r<hh else 0)
  for ll,mm,hh,bb,dd,vv in triples:w+=vv*(48 if r<dd else 44 if r<ll else -4 if r<mm else -2 if r<hh else -1 if r<bb else 0)
  from bisect import bisect_right
  for (aa,mm,hh,tt,bb,dd),W,C,C1,vv in quads:
   w+=vv*([C,C1,*[-z for z in W],0][bisect_right((dd,aa,mm,hh,tt,bb),r)])
  if w==0: finite(p,l,h);continue
  # For z=x/2>=0, sum_{j<=D} z^j/j! <= exp(z).
  # Residual bounded by first omitted term/(1-zmax/(D+2)).
  D=90
  need(h/2 < D+2,'exp positive remainder denominator')
  t=[Q(1,2**m*math.factorial(m)) for m in range(D+1)]
  if w>0:t.append(Q(1,2**(D+1)*math.factorial(D+1))/(1-h/(2*(D+2))))
  d=p+[Q(0)]*max(0,len(t)+1-len(p))
  for i,cc in enumerate(t):d[i+1]-=w*cc/(2*a)
  finite(d,l,h)
 stage='physical tail'
 tail(p,knots[-1],max(Q(1),Q(n)))
 a1,b1=ataninv(5);a2,b2=ataninv(239)
 pl,ph=16*a1-4*b2,16*b1-4*a2
 selfterm=a*sum((2*i+1)*v for i,v in enumerate(c))/2
 moment=sum((-1)**i*(2*i+1)*v for i,v in enumerate(c))
 C=selfterm+2*(ph if moment>=0 else pl)*moment/a**2+sum(Q(k,2)*w for l,h,k,w in bands)
 C+=sum(12*v for l,m,h,d,v in nested)
 C+=sum(Q(K*(L-K+1),2)*v for l,m,h,d,K,L,v in wide)
 C+=sum(24*v for ll,mm,hh,bb,dd,v in triples)
 C+=sum(Q(C0,2)*v for _,_,C0,_,v in quads)
 C=(1-ep)*(C+eta*(sl/2+2*ph/sl**2)+eta2*(sl2/2+2*ph/sl2**2))
 up=math.ceil(C*10**12)
 if 'ceiling12' in j: need(up<=j['ceiling12'],'advertised ceiling')
 print(f'ACCEPT two-scale secondary={sl} mass={ep} n={n} polescale={a}, {len(bands)} ordinary + {len(nested)} nested + {len(wide)} wide bands, {checks} Bernstein boxes, depth={mindepth}, upper={up//10**12}.{up%10**12:012d}, numerator={up}/10^12')
 return up
