"""Reconstruct guard bounds and the closed-ray Fourier polynomial."""
from fractions import Fraction as F
from math import comb,ceil
from itertools import product
from pathlib import Path
import sys,json
from bernstein import prove
def need(p,why):
    if not p:raise ValueError(why)
def main():
    j=json.loads(Path(sys.argv[1]).read_text())
    D=j['scale'];alpha=F(j['alpha']);d=[F(z,D) for z in j['c']];n=len(d)
    need(sum(d)==1 and alpha>0,'mass')
    # Fourier(v-q) multiplier. z=k²/(alpha²+k²); use degree n=len(d).
    A=[D*comb(n,l) for l in range(n+1)]
    for i,c in enumerate(j['c']):
        for l in range(i+1):
            w=(-1)**(i+l)*c*comb(2*i+1,2*l+1)
            for h in range(n-i):
                A[1+l+h]-=w*comb(n-i-1,h)
    need(A[0]==D and A[-1]==0,'spectral endpoints')
    ep=F(j.get('second_mass',0))
    if ep:
        b=F(j['second_pole']);beta=(b/alpha)**2;eta=ep/(1-ep)
        need(0<b<alpha and 0<ep<1,'secondary pole normalization')
        # In z=k²/(k²+a²), add Yukawa ratio beta(1-z)/(z+beta(1-z)).
        # Multiplication in the homogeneous power basis (1-z)^(n-l) z^l.
        C=[beta*v+w+(eta*beta*D*comb(n,l) if l<=n else 0) for l,(v,w) in enumerate(zip(A+[0],[0]+A))]
        if 'eta_extra' in j:
            b2=F(j['extra_pole']);e2=F(j['eta_extra']);be2=(b2/alpha)**2
            need(0<e2<eta and b<b2<alpha,'two positive slow poles')
            # C already represents one pole. Multiply by the second denominator,
            # add e2 * [be2*(1-z)/den2 - beta*(1-z)/den1] *den1*den2
            # = e2*(be2-beta)*z*(1-z); raise numerator degree by n, via (p+z)^n.
            C=[be2*v+w+(e2*(be2-beta)*D*comb(n,l-1) if 1<=l<=n+1 else 0) for l,(v,w) in enumerate(zip(C+[0],[0]+C))]
        need(C[-1]==0,'mixed infinity')
        leaves=prove([F(x,comb(len(C)-1,l)) for l,x in enumerate(C)])
    else:
        leaves=prove([F(x,comb(n,l)) for l,x in enumerate(A)])
    # For every nested certificate, independent distance/cos tests with all
    # ordered endpoint combinations (external proven Tammes constants).
    beta13,beta14=map(F,['.542636486829','.563950300360'])
    multi=[]
    for lo,m,hi,z,v in j.get('nested',[]):
        a,m,b,z=map(F,(lo,m,hi,z))
        need(0<z<a<m<b and v>=0,'nested endpoint order')
        boxes={'D':[z,a],'I':[a,m],'O':[m,b]}
        for g,h in ('II','IO','OO','DI','DO'):
            bound=beta14 if g==h=='O' else beta13
            need(all(u*u+t*t-a*a<2*bound*u*t for u,t in product(boxes[g],boxes[h])),'mixed corner')
        multi.append(12*F(v,D))
    # Compare any wider S^2 code against frozen, separately checked reference record.
    ref=Path(__file__).resolve().parents[1]/'data/cap_inequalities.json'
    import hashlib
    need(hashlib.sha256(ref.read_bytes()).hexdigest()=='325a2d1ee608f27ee27ac4061f147df0db19f867566a8375a6e4abb8f26fc9fe','reference table altered')
    R=json.loads(ref.read_bytes())['certificates']
    for lo,m,hi,z,K,L,v in j.get('wide',[]):
        a,m,b,z=map(F,(lo,m,hi,z));W=L-K+1
        need(K in (12,13) and L in (15,16) and W>1 and 0<z<a<m<b and v>=0,'wide parameters')
        ci=beta13 if K==12 else beta14;co=F(R[str(L)]['cosine'])
        need(ci<co,'code ordering')
        boxes={'D':[z,a],'I':[a,m],'O':[m,b]}
        for g,h in ('II','IO','OO','DI','DO'):
            for u,t in product(boxes[g],boxes[h]):
                v0=(u*u+t*t-a*a)/(2*u*t)
                need(v0<=co if g==h=='O' else v0<ci,'wide corner')
        # Independent integrality check of all extreme local count pairs (s guards).
        for guard in (0,1):
            feasible=[(i,o) for i in range(K+1) for o in range(L+1)
                       if i+guard<=K and i+o+guard<=L and (not o or i+guard<=K-1)]
            need(max(W*i+o for i,o in feasible)==W*(K-guard),'wide cardinality')
        multi.append(K*W*F(v,2*D))
    # Three-colour extension: independently check all box pairs and weights.
    for lo,m,h,hi,z,v,gram in [list(row)+[False] for row in j.get('triple',[])]+[list(row)+[True] for row in j.get('gram3',[])]:
        a,m,h,b,z=map(F,(lo,m,h,hi,z))
        need(0<z<a<m<h<b and v>=0,'invalid triple')
        I,M,O,G=(a,m),(m,h),(h,b),(z,a)
        co=F(R['15']['cosine'])
        for A,B,c in ((I,I,beta13),(I,M,beta13),(I,O,beta13),(G,I,beta13),(G,M,beta13),(G,O,beta13),(M,M,beta14),(M,O,beta14),(O,O,co)):
            for u,t in product(A,B):
                dot=(u*u+t*t-a*a)/(2*u*t)
                need(dot<=c if A==B==O else dot<c,'triple angular corner')
        for s in (0,1):
            bound=max((6*i+3*m+o) for i,m,o in product(range(16),repeat=3) if i+s+(m+o>0)<=12 and i+m+s+(o>0)<=13 and i+m+o+s<=15)
            need(bound==72-6*s,'triple degree')
        if gram:
            for c in (beta13,beta14):
                mid=(c+co)/2
                need(1-mid>3*(co-c)/2>0,'Gram rank')
            for s in (0,1):
                prefix=lambda n:(n>0)+(n>=4)
                best=max(4*i+2*m+o for i,m,o in product(range(16),repeat=3) if i+s+prefix(m+o)<=12 and i+m+s+prefix(o)<=13 and i+m+o+s<=15)
                need(best==48-4*s,'Gram counts')
        multi.append((24 if gram else 36)*F(v,j['scale']))
    from fourcheck import caps as verify_caps, check as valid4
    if any(j.get(key) for key in ('wide','triple','gram3','four')):
        verify_caps()
    for a,m,n,h,b,g,ws,c,c1,w in j.get("four",[]):
        need(w>=0,"quartet weight");valid4([a,m,n,h,b,g],ws,c,c1);multi.append(F(w*c,2*D))
    ordinary=[]
    for a,b,k,v in j['bands']:
        a,b=map(F,(a,b))
        need(0<a<b and 1<b/a<F(3,2) and k in (12,13) and v>=0,'invalid ordinary')
        need(1-a*a/(2*b*b)<(beta13 if k==12 else beta14),'single-shell angle')
        ordinary.append(k*F(v,2*D))
    base=alpha*sum((2*i+1)*c for i,c in enumerate(d))/2
    moment=2*sum((-1)**i*(2*i+1)*c for i,c in enumerate(d))/alpha**2
    # 30-digit decimal enclosure proved by independent Machin alternation.
    def az(k):
        s=sum((F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(25)),F(0))
        return s-F(1,51*k**51),s
    pi_lo=16*az(5)[0]-4*az(239)[1];pi_hi=16*az(5)[1]-4*az(239)[0]
    J=base+sum(ordinary)+sum(multi)+(pi_hi if moment>=0 else pi_lo)*moment
    if ep:
        b=F(j['second_pole'])
        # f_b(0)=b, int exp(-br)/r d³r =4*pi/b².
        J=(1-ep)*J+ep*(b/2+2*pi_hi/b**2)
    if 'eta_extra' in j:J+=(1-ep)*F(j['eta_extra'])*((b2-b)/2+2*pi_lo*(1/b2**2-1/b**2))
    upper=ceil(J*10**12)
    if len(sys.argv)>2:need(upper==int(sys.argv[2]),'wrong claimed upper')
    print('PASS primal spectrum closed ray:',leaves,'Bernstein leaves. Independent exact geometric corners and outward objective:',upper,'/ 10^12.')
if __name__=='__main__':main()
