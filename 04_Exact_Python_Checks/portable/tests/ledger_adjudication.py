"""R73 root cross-check: form the three charge formulas independently of ledger.py.
The R72 stand-alone verifier still supplies the all-ray and admission checks.
This program takes the pristine R72 standalone/ directory as its only argument.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial,ceil
from hashlib import sha256
import sys

if not __debug__ or sys.version_info<(3,10) or len(sys.argv)!=2:
    raise SystemExit("python -I -S -B ledger_adjudication.py STANDALONE")
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import screen
import geometry

def f(s):
    return Q(s)

def cap(height,radius):
    return height**2*(radius-height/3) # omit pi, which cancels in volume ratios

def equal_lens(d,r):
    rho=d/2
    return 2*cap((d-r)/2,rho)/(4*rho**3/3) if r<d else Q(0)

def frac_intersection(r,R,t):
    assert abs(R-t)<r<R+t
    plane=(r*r+R*R-t*t)/(2*r)
    h1,h2=R-plane,t-(r-plane)
    assert 0<h1<2*R and 0<h2<2*t
    return (cap(h1,R)+cap(h2,t))/(4*R**3/3)

def exp_major(z,j=76):
    assert 0<z<j+1
    # Backward Horner for the finite Taylor sum, then the geometric tail.
    v=Q(0)
    for k in reversed(range(j)):
        v=v*z+Q(1,factorial(k))
    return v+(z**j/factorial(j))/(1-z/(j+1))

def e24(interval):
    return int(interval[0]*10**24//1),ceil(interval[1]*10**24)

def interval_exact(c):
    return e24((c,c))

def sig(c):
    return sha256((hex(c.numerator)+"/"+hex(c.denominator)).encode()).hexdigest()

def run():
    (base,p,vp)=screen.build()
    assert vp>0
    _,u,bill=geometry.check_geometry()
    C0=tuple(c+bill for c in base)
    assert e24(C0)==(1448053927468053081215646,1448053927468053081215647)
    D=f('1.345'); alpha=f('2.97e-10'); lam=f('4.12e-13')
    pi1=f('3.141592653589793238462643383279'); pi2=f('3.141592653589793')
    assert pi2<pi1<screen.pi_bounds()[0]
    credit1=alpha*(1-Q(6)/(pi1*D**3))-lam*f('181.9636')/2
    s=screen.s
    X=f('5.54')*s
    eta=s*vp/(2*screen.M*X*exp_major(screen.beta*X))
    J=f('4.27')
    assert ceil(2*J*J*(2*pi2-f('4.681')))==59
    credit2=59*eta/2
    radius=f('1.635')/2; t=f('.399'); tau=f('1.39e-12'); p_near=f('4.70e-13')
    def w(r):return equal_lens(2*radius,r)+2*frac_intersection(r,radius,t)
    wstar=w(f('1.112'))
    assert 17*(1-w(f('1.15'))/wstar)>2 and 17*(1-w(f('1.18'))/wstar)>3
    a=4+2*(t/radius)**3
    b=36/(pi2*(2*radius)**3)
    # Affine formula written from endpoint values rather than the production ledger's slope.
    def lower(q):
        return p_near*(q-6/(pi2*f('1.4')**3)) \
            + tau*(17*(a*q-b)/wstar-132*q)/6 + f('1e-5')*(1-q)
    assert lower(Q(1))<lower(Q(0))
    credit3=lower(Q(1))
    got=(credit1,credit2,credit3)
    assert [interval_exact(a) for a in got]==[(26389357804736,26389357804737),(8841080540572,8841080540573),(13374150907286,13374150907287)]
    assert tuple(map(sig,got))==('af408c17339e4399b8742983a02ece7ea881da71752d2fa501f8aa790153829b','288fe5f75022efd921d88d859f7c9986fc652055ecc0f0dbf46a3ec014029b97','d3cbe81158d70c84cc549daf91caa214336f818d9cfe63b6e809973b271ba26a')
    C=tuple(v-sum(got) for v in C0)
    assert e24(C)==(1448053927419448491963051,1448053927419448491963052)
    tick=ceil(C[1]*10**12)
    assert tick==1448053927420 and C[0]>Q(tick-1,10**12)
    print('C0 E24',e24(C0),'charges E24',[interval_exact(v) for v in got])
    print('C E24',e24(C),'tick',tick)
    print('R73_ROOT_LEDGER_PASS',flush=True)

if __name__=='__main__':run()
