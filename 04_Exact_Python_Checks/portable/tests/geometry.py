"""SA2; argument is the unpacked R72 standalone directory. No optimizations."""
import sys,json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,ceil
if not __debug__ or sys.version_info<(3,10): raise SystemExit('Python 3.10+ without -O')
base=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(base))
import geom_catalogue as cat  # only for mapping the address space and obtaining actual fees
unit=10**8
def box(x):
    n=10**24
    j=isqrt(x.numerator*n*n//x.denominator)
    assert F(j,n)**2<=x<F(j+1,n)**2
    return F(j,n),F(j+1,n)
sqlo,sqhi=box(F(5))
d,h13,h14=map(F,['.68269','.542636486829','.563950300360'])
def prefix():
    # Lower/upper via Machin's series, reversed on subtracted term.
    def atan(q,n):return sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))
    lo=16*atan(5,14)-4*atan(239,15)
    hi=16*atan(5,15)-4*atan(239,14)
    a,b=F('.24'),F('.27')
    counts=[]
    ac=2
    for j in range(42,140):
        R=F(j,20)
        n=2
        for u in (F(k,20) for k in range(1,j)):
            for smooth,r,offset in [(False,R-a,F('7.32')),(True,R-b,F('4.681'))]:
                if smooth:
                    if not b<u<r<=4:continue
                elif u>r-a or 4*(r-u)*(r-a)<5*a*u: continue
                n=max(n,ceil(u*r*(2*lo*(r*r-u*u)/3-offset)/(r-u)))
        if n>ac:counts.append((j,n));ac=n
    assert len(counts)==91 and counts==[tuple(map(int,z.split(','))) for z in (base/'data/stability_prefixes.csv').read_text().splitlines()]
    # Assign the first guaranteed containing radius to each rank, excluding i,j.
    B=F('.683')
    cost=sum((F(j,20)**-3+(F(j,20)+B)**-3)**2 for k in range(3,ac+1) for j in [next(j for j,n in counts if n>=k)])
    assert cost>F('.30731')>F('.299461')>32*hi*(hi-B**-3)
    print('SA2 prefixes',len(counts),counts[0],counts[-1],'rank lower floor E12',cost*10**12//1)
prefix()
def pent(t,r,A,M,h,left,right):
    t,r,left,right=map(F,[t,r,left,right])
    assert t>A and r<M and t*t<2*r*r*(1-h)
    assert A<left and left**2<(r*r-t*t/4)*(5-sqhi)/2<(r*r-t*t/4)*(5-sqlo)/2<right**2
weights=json.loads((base/'data/geom_g0.json').read_bytes())
cols=cat.enumerate_cols()
counts=Counter(); active=set()
for addr,f in zip(weights['idx'],weights['weights'],strict=True):
    if not f:continue
    assert addr not in active and f>0
    active.add(addr)
    i,key,args,extra=cols[addr]
    a,b,A,c,k,m,g=cat.R[i]
    h=h13 if k==12 else h14
    assert d<A<a<m<=b and A<c<=g<b and (k==12 or k==13 and m==b and c==g)
    assert a>h*b
    for X,Y,t,H in [((a,m),(a,m),c,h),((a,m),(m,b),g,h),((m,b),(m,b),g,h14)]:
        for x in X:
            for y in Y: assert x*x+y*y-t*t<2*x*y*H
    W=b*b-a*a
    assert 0<W<d*d
    assert b*b-A*A/4+(W/A)**2+W**2/(4*a*a-g*g)<A*A
    if key=='angnew':
        assert k==12 and A>=F('1.08') and a>=F('1.075') and m<=F('1.173') and A<F(args[0],1000)<c<=F('1.122')
        counts['angular']+=1
        continue
    if key=='k13':
        assert addr==31022 and i==68 and k==13
        pent('1.075','1.177',A,m,h,'1.230','1.231')
        U=F('1.075');labels='cg'
    else:
        assert key in ('columns','tight')
        U=F(args[1],unit)
        labels=('c' if args[2] else '')+('g' if args[3] else '')
        if not U:
            assert not labels and not extra
            counts['plain'+str(k)]+=1
            continue
        assert k==12 and U>=F('1.0976')
        if addr==29888:
            assert i==466 and labels=='cg' and U==F('1.0976')
            pent(U,'1.172',A,m,h,'1.217','1.218')
    counts[key+labels+('-wide4' if i>=437 and 'g' in labels and b<=F('1.1875') else '')]+=1
    expected=[]
    for label in labels:
        if k==13 and label=='g':continue # combine both at double rate
        wide=label=='g' and i>=437
        M,t=(m,c) if label=='c' else (b,g)
        assert A<U<t
        ell=F('1.099' if wide else '1.120')
        assert M<=F('1.17965' if k==13 else '1.1875' if wide else '1.173')
        lo,hi=(v+h*M for v in box(U*U-(1-h*h)*M*M))
        assert ell<lo<hi<M
        def chord(l):return M*M-(U/2+(M*M-l*l)/(2*U))**2
        T=box(chord(lo)*(5-sqhi)/2)[0]*unit//1
        assert T==box(chord(hi)*(5-sqlo)/2)[1]*unit//1
        assert T>=(118900000 if k==13 else 117670000 if wide else 118200000)
        H=M*M-U*U/4
        x=1-A*A/(2*H)
        assert (sqhi-1)/4<x<F(1,2) and (M*M-ell*ell)*(1/(4*ell*ell-t*t)+1/U**2)<1-x
        y2=16*H*x*x*(1-x*x)
        Y=ceil(box(y2)[1]*unit)
        assert (Y-1)**2<unit*unit*y2<=Y**2
        if key=='columns':
            ceiling=176000000 if wide else 172000000 if A>=F('1.08') else 175000000 if A>=F('1.07') else 178000000
            assert Y<=ceiling
            Y=ceiling
        if k==13:cuts,rates=[123,138,150],[5,4,5,4]
        elif wide:cuts,rates=[119,131,148],[4,4,5,4]
        else:cuts,rates=[132,145],[4,5,4]
        edges=[T]+[v*10**6 for v in cuts]+[Y]
        rate=160 if k==13 else 80
        expected.append((int(U*unit),int(t*unit),-rate))
        expected.extend((p,q,rate*j) for p,q,j in zip(edges,edges[1:],rates))
    assert extra==expected,(addr,extra,expected)
assert len(active)==425 and {29888,31022}<=active
print('SA2 per-class admission',sorted(counts.items()))
print('SA2_GEOMETRY_PASS')
