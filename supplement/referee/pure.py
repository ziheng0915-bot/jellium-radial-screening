"""Independent reference perturbation and dilation in z=k²/(784+k²) projective coordinate."""
from pure_symbol import coefficients
from machin import Q,PL,atanin,Path,json
from polynomial import Bernstein
from math import ceil,comb,factorial
from bernstein import prove
from pathlib import Path
P=Path(__file__).resolve().parent; PU=16*atanin(5)[1]-4*atanin(239)[0]
def run():
 j=json.loads((P.parent/'data/pure_base.json').read_bytes());w=json.loads((P.parent/'data/pure_2pt_screen.json').read_bytes())
 a,m=coefficients();s,b,e=map(Q,[w['dilation'],w['a'],w['epsilon']]);assert a>b>0 and 0<e<1 and s>0
 # mu' = mu - 2 e b k²/(k²+b²)². Substitute t=1-z, clear 1-z and positive denominator.
 z=[sum(c*comb(h,i)*(-1)**i for h,c in enumerate(m[1:]) if h>=i) for i in range(len(m)-1)]
 d=b*b;v=a*a-d;p=[Q()]*(len(z)+2)
 for i,c in enumerate(z):p[i]+=c*d*d;p[i+1]+=2*c*d*v;p[i+2]+=c*v*v
 p[1]-=2*e*b*a*a;cer=Bernstein();cer.finite(p,Q(0),Q(1),'new pure symbol')
 c=[Q(x,j['scale']) for x in j['c']]
 # Independent real-space certification: project x=2*a*r onto the unit segment,
 # with x = u/(1-u). The positive multiplier (1-u)^n represents
 # each Laguerre monomial x^h as u^h (1-u)^(n-h). Thus the Bernstein
 # coefficient of index h is the monomial coefficient divided by C(n,h).
 n=len(c)-1
 radial=[sum(c[j]*(-1)**h*comb(j,h) for j in range(h,n+1))/factorial(h)/comb(n,h) for h in range(n+1)]
 assert prove(radial)>0, 'base complement not nonnegative on the physical half-line'
 A=(a*sum((2*i+1)*t for i,t in enumerate(c))-e)/2
 B=2*sum((2*i+1)*(-1)**i*t for i,t in enumerate(c))/a**2+4*e/b**3
 assert min(A,B)>0
 lo,hi=[ceil((s*A+p*B/s**2)*10**12) for p in (PL,PU)];assert lo==hi==w['upper12']
 print('Independent complementary-coordinate pure bound, nonnegative q and spectral Bernstein boxes',cer.boxes,'upper ticks',hi)
if __name__=='__main__':run()
