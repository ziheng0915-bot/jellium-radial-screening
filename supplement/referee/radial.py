"""Referee: direct interval-specific real polynomial in projective coordinates.
Independent of producer's shifted monomial and Bernstein implementations.
Input: one physical screen. Profiles are per pair, density 1.
"""
from fractions import Fraction as Q
from math import ceil, comb, factorial, lcm
from pathlib import Path
import json,sys
from bernstein import prove
def need(p,m):
    if not p:raise ValueError(m)
def Bpoly(poly,lo,hi):
    # Coefficients in basis t^k (1-t)^(n-k) with x=lo*(1-t)+hi*t.
    # Homogeneous Horner recurrence, all intermediate values integral.
    n=len(poly)-1
    ds=lcm(*(q.denominator for q in poly)); ar=[int(q*ds) for q in poly]
    den=lcm(lo.denominator,hi.denominator); a,b=int(lo*den),int(hi*den)
    w=[ar[-1]];z=1
    for i in range(1,n+1):
        z*=den;c=ar[-i-1]*z
        w=[a*u+b*v+c*comb(i,k) for k,(u,v) in enumerate(zip(w+[0],[0]+w))]
    return [Q(v,ds*z*comb(n,i)) for i,v in enumerate(w)]
def raiseB(b,n):
    m=len(b)-1
    if n==m:return b
    return [sum((comb(m,j)*comb(n-m,i-j)*b[j] for j in range(max(0,i-(n-m)),min(m,i)+1)),Q())/comb(n,i) for i in range(n+1)]
def exp_pair(t):
    need(0<=t<256,'exp range');x=t/256
    v=sum((x**j/factorial(j) for j in range(30)),Q());u=v+2*x**30/factorial(30)
    S=1<<190;a=v*S//1;b=ceil(u*S)
    for _ in range(8):a=a*a//S;b=-((-b*b)//S)
    return Q(a,S),Q(b,S)
def verify(j):
    d=j['scale'];a=Q(j['alpha']);n=j['n']
    need(d>0 and a>0 and len(j['c'])==n+1 and sum(j['c'])==d,'normalization')
    P=[Q((-1)**m*sum(x*comb(k,m) for k,x in enumerate(j['c']) if k>=m),d*factorial(m)) for m in range(n+1)]
    if j.get('second_mass'):
        ep,b=Q(j['second_mass']),Q(j['second_pole'])
        need(0<ep<1 and 0<b<a,'secondary pole')
        # After division by (1-ep), physical margin gains eta*exp[(a-b)r].
        # Retain terms through degree n instead of the producer order 64.
        eta=ep/(1-ep);q=(1-b/a)/2
        epoles=[(eta,q)]
        if 'eta_extra' in j:
            e2,b2=Q(j['eta_extra']),Q(j['extra_pole']);need(0<e2<eta and b<b2<a,'mixed positive masses')
            epoles=[(eta-e2,q),(e2,(1-b2/a)/2)]
        base=P[:];n=n+12;P += [Q()]*(n+1-len(P));P=[v+sum(e0*q0**i for e0,q0 in epoles)/factorial(i) for i,v in enumerate(P)]
    # Discontinuities represented as signed changes of the lower profile.
    changes={Q():Q()};start=Q()
    def put(w,pairs):
        nonlocal start
        start+=w*pairs[0][1]
        for idx,(r,rate) in enumerate(pairs):changes[r]=changes.get(r,0)+w*((pairs[idx+1][1] if idx+1<len(pairs) else 0)-rate)
    for x,y,k,v in j['bands']:
        x,y=map(Q,(x,y))
        g=Q(ceil((y-x*x/y)*10000),10000)
        seq=[(g,k),(x,k-1),(y,-1)] if j.get('refined') else [(x,k),(y,-1)]
        put(Q(v,d),seq)
    for x,y,b,g,v in j.get('nested',[]):
        x,y,b,g=map(Q,(x,y,b,g));put(Q(v,d),[(g,24),(x,22),(y,-2),(b,-1)])
    for x,y,b,g,k,l,v in j.get('wide',[]):
        x,y,b,g=map(Q,(x,y,b,g));w=l-k+1;put(Q(v,d),[(g,k*w),(x,(k-1)*w),(y,-w),(b,-1)])
    for x,m,h,b,g,v in j.get('triple',[]):
        x,m,h,b,g=map(Q,(x,m,h,b,g));put(Q(v,d),[(g,72),(x,66),(m,-6),(h,-3),(b,-1)])
    for x,m,h,b,g,v in j.get('gram3',[]):
        x,m,h,b,g=map(Q,(x,m,h,b,g));put(Q(v,d),[(g,48),(x,44),(m,-4),(h,-2),(b,-1)])
    for aa,mm,nn,hh,bb,gg,ws,C,C1,v in j.get("four",[]):
        put(Q(v,d),list(zip(map(Q,(gg,aa,mm,nn,hh,bb)),[C,C1,*[-w for w in ws]])))
    # Independent physical certification piece by piece. Taylor expand only in
    # the LOCAL distance from the left endpoint, enclose exp at that endpoint
    # by fixed point repeated squaring. Endpoints use both one-sided limits.
    w=start;cuts=sorted(changes);leaves=0
    for r,s in zip(cuts,cuts[1:]):
        w+=changes[r]
        x,h=2*a*r,2*a*(s-r)
        B=Bpoly(P,x,x+h)
        if w:
            l,u=exp_pair(x/2);K=max(18,ceil(h)+22);z=h/2
            t=[z**j/factorial(j) for j in range(K+1)]
            if w>0:
                need(z<K+2,'ray remainder ratio')
                t.append(z**(K+1)/factorial(K+1)/(1-z/(K+2)))
            # Strong direction: q - w >=0 after positive r e^(ar).
            e=(u if w>0 else l)*w/(2*a)
            poly=[e*(x*p+h*q) for p,q in zip(t+[0],[0]+t)]
            degree=max(n,len(poly)-1);B=raiseB(B,degree)
            lower=raiseB(Bpoly(poly,Q(0),Q(1)),degree)
            B=[p-q for p,q in zip(B,lower)]
        leaves+=prove(B,55)
    need(w+changes[cuts[-1]]==0,'tail profile not zero')
    # Bernstein for P(x), x=x0+t/(1-t), [x0,infty]; Taylor coefficients at x0.
    z=2*a*cuts[-1]
    # Direct local Taylor in t=x-z of original polynomial, refreshed exponential lower bound at every slab.
    # Once every coefficient of their sum in t is nonnegative the entire remaining ray follows.
    m=0
    while True:
        m+=1;need(m<=55,'tail unresolved')
        terms=[]
        for e0,q0 in epoles:
            t=q0*z;doublings=0
            while t>=250:t/=2;doublings+=1
            el=exp_pair(t)[0]
            for _ in range(doublings):el=el*el
            terms.append((e0*el,q0))
        poly=[sum(base[k]*comb(k,j)*z**(k-j) for k in range(j,len(base)))+sum(e0*q0**j for e0,q0 in terms)/factorial(j) for j in range(n+1)]
        if min(poly)>=0:leaves+=1;break
        step=Q(16);leaves+=prove(Bpoly(poly,Q(),step),55);z+=step
    print('Independent localized exponential tail: blocks',m,'monomial-positivity threshold x',z,flush=True)
    print('PASS independent physical finite intervals:',len(cuts)-1,'+ infinite tail; projective Bernstein leaves:',leaves,flush=True)
if __name__=='__main__':verify(json.loads(Path(sys.argv[1]).read_bytes()))
