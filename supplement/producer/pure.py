"""Pure-class upper by adding one positive exponential to q12=v-f12; exact, stdlib."""
from pure_polynomial import P,polynomial,bern,sign
from pathlib import Path
from fractions import Fraction as F
from math import ceil
import json,sys

from base_screen import PI_HI,PI_LO,verify_primal
def verify(w,test=None):
 j=json.loads((P.parent/'data/pure_base.json').read_bytes());A=F(j['alpha']);a=F(w['a']);e=F(w['epsilon']);s=F(w['dilation'])
 if test=='--negative-step':e*=2
 assert e>0 and a>0 and s>0 and not j['bands']
 assert verify_primal(j)==1448106332114
 mu,D=polynomial(j); assert not mu[0]
 # mu_new/t = mu_old/t - 2 eps a A²(1-t)/(A²+(a²−A²)t)² .
 # Clear the positive denominator then prove strict positivity over [0,1].
 M=[F(0)]*(len(mu)+1);u=A*A;v=a*a-u
 for i,z in enumerate(mu[1:]):
  M[i]+=z*u*u;M[i+1]+=2*z*u*v;M[i+2]+=z*v*v
 R=2*e*a*u*D;M[0]-=R;M[1]+=R
 common=__import__('math').lcm(*(x.denominator for x in M));poly=[int(x*common) for x in M]
 ok,n,depth=sign(bern(poly,F(0),F(1)),F(0))
 if not ok:raise ValueError("new pure Fourier price goes negative")
 c=[F(v,j['scale']) for v in j['c']]
 E0=A*sum((2*j+1)*v for j,v in enumerate(c))/2
 I0=2*sum((2*j+1)*(-1)**j*v for j,v in enumerate(c))/A**2
 # f' = f - e exp(-a r), q'=q+e exp(-a r) >=0.
 # f_s(r)=s f'(s r), v-f_s=s q'(s r) >=0, and Fourier weight is mu'(k/s).
 sf=E0-e/2;integ=I0+4*e/a**3  # 8 pi/a^3 is the 3D integral of the exponential
 assert sf>0 and integ>0
 lo,hi=sf*s+PI_LO*integ/s**2,sf*s+PI_HI*integ/s**2
 T=10**12;out=ceil(hi*T)
 claim=w['upper12']-(1 if test=='--negative-ceiling' else 0)
 if out!=claim:raise ValueError('unproved pure ceiling')
 assert ceil(lo*T)==out and out<1448106332114
 print('PURE_STEP_CERTIFIED',out,'Bernstein leaves',n,'depth',depth,'dilation',s)
 return out
if __name__=='__main__':
 w=json.loads((P.parent/'data/pure_2pt_screen.json').read_bytes());verify(w,sys.argv[1] if len(sys.argv)>1 else None)
