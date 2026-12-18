"""Finite adjunct to the real-credit proof; no archival files or stored endpoints.
Put beside verify_all.py and run python -I -S -B standalone_extras.py.
This is not a replacement for verify_all.py, nor a formal proof assistant.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import comb, ceil
from itertools import product
if not (__debug__ and sys.version_info >= (3,10) and sys.flags.isolated
        and sys.flags.no_site and sys.dont_write_bytecode):
    raise SystemExit("Python 3.10+, use -I -S -B, never -O")
sys.path.append(str(Path(__file__).resolve().parent))
from verify_all import enable_guard
enable_guard()
import ledger as L

a,b,u,v,H,h=map(Q,('1.09','1.20','1.15','1.18','1.699','2.3'))
assert (a,b,H,h)==(L.a,L.b,L.H,L.limit)
assert 0<a<L.m<u<v<b<H<h==2*u
assert L.G.const==Q('181.9636') and max(L.G.fees)==77
for gross in map(Q,('.00005','.000025')):
    assert (gross-L.alpha-77*L.lam)/2>L.cheap==Q('1e-5')
# For axial distance x the squared transverse radius is
# (A+B)/2 - x^2/4 - (A-B)^2/(4x^2), A,B the two squared arm lengths.
# Both partials positive; at equal A=B it decreases with x.
W=b*b-a*a
assert W<a*a and W/a<Q('.232')
lo,hi=Q('.90'),Q('1.07')
assert lo**2<a*a-b*b/4<=b*b-a*a/4<hi**2
def chord(z):
    return b*b-a*a/4+(hi-lo)**2/2+z*z-a*z/2
assert max(chord(0),chord(Q('.232')))<a*a
assert 4*b*b-H*H<H*H
radon=max(1-Q(1,2*i)-Q(1,2*j) for i,j in product(range(1,5),repeat=2) if i+j<=5)
assert radon==Q(7,12) and radon*b*b<a*a
print("LENS_AZIMUTH_RADON_PASS")
# Endpoint projection tests. Z decreases in each argument, stays positive.
assert h*h>2*b*b
def excluded(x,n,short):
    ys=[u]*short+[b]*(n-short)
    proj=sum((h*h-x*x-y*y)/(2*x) for y in ys)
    return n*sum(y*y for y in ys)-proj**2<comb(n,2)*a*a
def loss(x,cap):
    # n0 excluded even if all partners are at b, hence any n>=n0.
    n0=next(n for n in range(1,5) if excluded(x,n,0))
    feasible=[]
    for n in range(n0):
        for k in range(n+1):
            # k short partners: every subset of i with j short is necessary.
            if any(excluded(x,i,j) for i in range(1,n+1)
                   for j in range(max(0,i-n+k),min(i,k)+1)):continue
            feasible.append(n+k)
    assert max(feasible)<=cap,"direction budget"
    return max(feasible)
assert loss(v,2)==2 and loss(b,3)==3
# Arms below u cannot be paired beyond h with another below u.
# d^2-6d-(17d-132), 2[C(m,2)-(m-1)], 2[C(m,2)-(2m-3)]:
# match coefficients of (n-k)(n-k-1), nonnegative on every integer.
for k,linear,constant in ((11,-6-17,132),(1,-1-2,2),(2,-1-4,6)):
    assert (linear,constant)==(-2*k-1,k*(k+1))
R,t=L.R,L.t
assert 2*t<a and R-t<a<b<R+t<2*R==L.J<H
# 2 cross-overlaps normalized by the larger volume, from cap heights.
# For partial overlap the derivative of the unnormalized volume is
# -pi ((R+t)^2-r^2)(r^2-(R-t)^2)/(4r^2). Both factors are positive.
def overlap(r):
    x=(R*R+r*r-t*t)/(2*r)
    def cap(z,y):return y*y*(3*z-y)
    cc=(cap(R,R-x)+cap(t,t-r+x))/(4*R**3)
    lens=2*cap(R,R-r/2)/(4*R**3)
    assert lens+2*cc==L.w(r)
    return lens+2*cc
w0=overlap(L.m)
assert overlap(a)>w0>overlap(u)>overlap(v)>overlap(b)>0
assert 17*(w0-overlap(u))>2*w0 and 17*(w0-overlap(v))>3*w0
def tariff(views):
    assert 3*2*views<=1,"far chord overspend"
    assert 2*17*views==Q(17,3),"near surplus normalization"
    slope=L.c+views*L.tau*(17*(4+2*(t/R)**3)/w0-132)-L.cheap
    intercept=L.cheap-L.c*6/(L.pl*L.d**3)-views*L.tau*17*36/(w0*L.pl*L.J**3)
    assert slope<0 and 0<slope+intercept==L.short_payment()
tariff(Q(1,6))
print("LONG_PARTNERS_INTEGER_OVERLAP_Q_PASS")
def atan(n,k):
    return sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k))
pi_lo=16*atan(5,34)-4*atan(239,35)
pi_hi=16*atan(5,35)-4*atan(239,34)
assert 3<L.pl<L.pi60<pi_lo<pi_hi<Q(22,7)
J=Q('4.27')
r0,r1=J-1,J+1
p=r0/(2*J)
assert 0<p<1 and 1-p==r1/(2*J)
def tent(r):
    return 1/max(J,r)-p/max(r0,r)-(1-p)/max(r1,r)
# Piecewise affine in reciprocal radius, zero outside the two knots.
assert tent(r0)==tent(r1)==0 and tent(J)==1/(2*J**2)
assert J**2-p*r0**2-(1-p)*r1**2==-3
def outer(depth,cap):
    z=Q('.27')
    assert h<r0-z==3 and r1+z==Q('5.54')
    assert depth-r1-z>=7 and depth-r1>=3,"bulk depth"
    # Probability averaging can only reduce the supremum.
    assert all(ceil((2*pi-cap)/tent(J))==59 for pi in (pi_lo,pi_hi)),"annulus count"
outer(13,Q('4.681'))
print("TENT_DEPTH_COUNT_PASS")
for f,args,reason in [(loss,(b,2),"direction budget"),(tariff,(Q(1,5),),"far chord overspend"),
                      (outer,(12,Q('4.681')),"bulk depth"),(outer,(13,Q('4.70')),"annulus count")]:
    try:f(*args)
    except AssertionError as e:
        if str(e)!=reason:raise
        print("EXPECTED_REJECTION",reason)
    else:raise RuntimeError("missed negative control: "+reason)
print("R72_READER_CHECKS_PASS")
