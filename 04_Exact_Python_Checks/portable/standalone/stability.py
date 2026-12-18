"""Arithmetic for the analytic bulk lemma. No catalogue or project dependencies."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import ceil, isqrt
from pathlib import Path
import sys
if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit('Use Python 3.10+ without -O')


def _pi():
    # Machin, with the last omitted term positive for even length.
    def at(d, n):
        return sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(n))
    return 16*at(5, 32)-4*at(239, 33), 16*at(5, 33)-4*at(239, 32)


def _hessian():
    # Check the transposition identity on the full matrix-unit basis.
    def J(a, b, i, k):
        return int(a == i and b == k) - int(b == i and a == k)
    for i, j, k, l in product(range(3), repeat=4):
        assert sum(J(a,b,i,k)*J(a,b,j,l) for a,b in combinations(range(3),2)) == (
            int(i == j and k == l) - int(i == l and j == k))
    assert sum(x*y for x,y in zip((-2,1,1),(-1,1,1))) == 4
    # Countercheck: whole-matrix symmetry does not imply the needed block symmetry.
    z = [int(i//3 == i%3) for i in range(9)]
    H = [[i*j for j in z] for i in z]
    assert all(sum(H[k+i][k+i] for i in range(3)) == 1 for k in (0,3,6))
    assert H[0][4] != H[1][3] and sum(i*i for i in z) == 3


def _caps(d, a, ap, pl, pu):
    assert 0 < a < ap and 2*ap < d and pu*d**3 < 1 and 3-2-ap > d
    A = 2*pu/3
    assert 1/a + A*d*d*(1+a/d)/(1-a/d)**2 < Q('7.32') < 8*pl/3
    # Hermite majorant of the normalized Poisson kernel at ap/d.
    t = ap/d
    h = Q(-3,5)
    w = Q(5,8)
    assert w*h + (1-w) == 0 and w*h*h + (1-w) == Q(3,5)
    x = 1+t*t-2*t*h
    root = Q(isqrt(x.numerator*10**60//x.denominator),10**30)
    assert 0 < root and root**2 <= x
    hermite = w*(1-t*t)/(x*root) + (1-w)*(1+t)/(1-t)**2
    assert hermite + t*t - 1 > 0
    assert 1/ap + A*d*d*(hermite + t*t - 1) < Q('4.52767')
    assert Q('4.52767') + A*ap*ap < Q('4.681')


def _prefixes(pl, a, ap, depth, both=True):
    # Even inner radii < .55 are included. A radius furnishes a single maximum.
    out = []
    previous = 2
    for j in range(42,140):
        r = Q(j,20)
        t, T = r-a, r-ap
        assert Q('.683') < r < depth
        best = 2
        for k in range(1,j):
            u = Q(k,20)
            if u <= t-a:
                c = 1/u - 1/t
                if c >= 5*a/(4*(t-a)*t):
                    best = max(best, ceil((2*pl*(t*t-u*u)/3-Q('7.32'))/c))
            if both and ap < u < T and 3+T <= depth:
                c = 1/u - 1/T
                best = max(best, ceil((2*pl*(T*T-u*u)/3-Q('4.681'))/c))
        if best > previous:
            out.append((r,best))
            previous = best
    return tuple(out)


def _lower(prefixes,b):
    prices = [(r**-3+(r+b)**-3)**2 for r,n in prefixes] + [Q(0)]
    assert all(x>y for x,y in zip(prices,prices[1:]))
    # No subtraction of lower counts as if they were lower annular counts.
    return sum((n-2)*(prices[i]-prices[i+1]) for i,(r,n) in enumerate(prefixes))


def check_stability(*, global_core=Q('.68'), bulk_core=Q('.68286'),
                    scale=Q('.999824805135299337'), depth=7, prefixes=None):
    """Return exact inputs and bounds. The analytic implications are in Sec. 4."""
    pl,pu = _pi()
    assert 3 < pl < pu < Q(22,7)
    b = Q('.683')
    gate = Q('.68269')
    assert depth == 7 and global_core == Q('.68'), 'global core and bulk depth'
    assert scale*global_core < gate < scale*bulk_core <= scale*b, 'scaled bulk gate'
    assert scale == Q('.999824805135299337') and bulk_core == Q('.68286')
    _hessian()
    a,ap = Q('.24'),Q('.27')
    _caps(global_core,a,ap,pl,pu)
    if prefixes is None:
        lines = (Path(__file__).resolve().parent/'data'/'stability_prefixes.csv').read_text(encoding='ascii').splitlines()
        prefixes = tuple((Q(int(j),20),int(n)) for j,n in (line.split(',') for line in lines))
    actual = _prefixes(pl,a,ap,depth)
    assert prefixes == actual and len(actual)==91, 'prefix witness'
    lower = _lower(actual,b)
    assert pl > b**-3
    upper = 32*pu*(pu-b**-3)
    assert lower > Q('.30731') > Q('.299461') > upper
    assert _lower(_prefixes(pl,a,ap,depth,False),b) < upper
    return dict(global_core=global_core, bulk_core=bulk_core, scale=scale, scaled_gate=gate,
                depth=depth, prefixes=actual, lower=lower, upper=upper, smoothed_cap=Q('4.681'))


if __name__ == '__main__':
    res = check_stability()
    print('strict prefixes',len(res['prefixes']),'lower floor E12',res['lower']*10**12//1,
          'upper ceiling E12',ceil(res['upper']*10**12))
    print('STABILITY_PASS')
