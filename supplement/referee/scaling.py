"""Independent energy and guard scaling at unit density."""
from machin import Q,Path,need,json,atanin
from math import ceil,comb,factorial
from bisect import bisect_right,bisect_left
import sys

pl=16*atanin(5)[0]-4*atanin(239)[1];pu=16*atanin(5)[1]-4*atanin(239)[0]
def coeff(j):
 d=j['scale'];c=j['c'];alpha=Q(j['alpha']);beta=Q(j['second_pole']);p=Q(j['second_mass'])
 need(sum(c)==d and 0<p<1 and 0<beta<alpha,'base')
 self=alpha*sum((2*i+1)*v for i,v in enumerate(c))/(2*d)
 volume=Q(2,d*alpha*alpha)*sum((-1)**i*(2*i+1)*v for i,v in enumerate(c))
 return self,volume,p,beta
def guards(j):
 for a,b,n,v in j['bands']:
  a,b=Q(a),Q(b);g=Q(ceil((b-a*a/b)*10000),10000)
  yield v,n,[g,a,b],[n,n-1,-1]
 for a,m,b,d,v in j['nested']:
  yield v,24,list(map(Q,(d,a,m,b))),[24,22,-2,-1]
 for a,m,b,d,k,l,v in j['wide']:
  t=l-k+1;yield v,k*t,list(map(Q,(d,a,m,b))),[k*t,(k-1)*t,-t,-1]
 for x,m,h,b,g,v in j.get('triple',[]):
  yield v,72,list(map(Q,(g,x,m,h,b))),[72,66,-6,-3,-1]
 for x,m,h,b,g,v in j.get('gram3',[]):
  yield v,48,list(map(Q,(g,x,m,h,b))),[48,44,-4,-2,-1]
 for a,m,n,h,b,g,ws,C,C1,v in j.get('four',[]):
  yield v,C,list(map(Q,(g,a,m,n,h,b))),[C,C1,*[-w for w in ws]]
def transformed(fn,s,expected=None):
 j=json.loads(Path(fn).read_bytes());s=Q(s)
 a,b,p,beta=coeff(j);a+=sum(Q(v*n,2*j['scale']) for v,n,_,__ in guards(j))
 # physical unit-density C[s]=s*(self+geometry)+s^-2*(integral/2).
 c=s*((1-p)*a+p*beta/2);h=((1-p)*b+2*p/beta**2)/s**2
 if 'eta_extra' in j:
  e2=Q(j['eta_extra']);b2=Q(j['extra_pole'])
  need(0<(1-p)*e2<p and beta<b2<Q(j['alpha']),'mixture')
  c+=s*(1-p)*e2*(b2-beta)/2;h+=2*(1-p)*e2*(1/b2**2-1/beta**2)/s**2
 u=ceil((c+(pu if h>=0 else pl)*h)*10**12)
 need(s>0,'invalid similarity')
 if expected is not None:need(u==int(expected),'wrong transformed upper ticks')
 print('Independent s, self, volume and guard-scale accounting:',s,'C_MB upper ticks',u,flush=True)
 return u

if __name__=='__main__':transformed(*sys.argv[1:])
