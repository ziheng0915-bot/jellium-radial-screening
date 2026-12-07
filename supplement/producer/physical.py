"""Certify the physical screen, its geometry, and the scaled upper objective."""
from pathlib import Path
from fractions import Fraction as Q
from math import ceil
import json, sys
from dilation import pieces
from price_check import pi_bounds
from verify_multi import call

def check(path, mode='screen'):
    screen = json.loads(Path(path).read_bytes())
    claim = 1448089485043
    if mode == 'bad-band':
        screen['bands'][0][1] = str(Q(screen['bands'][0][0])*Q('1.08'))
    elif mode == 'bad-cap':
        screen['four'][0][-3] -= 1
    elif mode == 'bad-ceiling':
        claim -= 1
    elif mode != 'screen':
        raise ValueError('unknown mode')
    s = Q(1000048676981,10**12)
    A,B = pieces(screen)
    assert min(A,B)>0
    ticks = ceil((s*A + pi_bounds()[1]*B/s**2)*10**12)
    if mode == 'bad-ceiling' and ticks != claim:
        raise ValueError('false outward ceiling')
    call(screen)
    if ticks != claim: raise ValueError('false outward ceiling')
    print('Physical producer upper ticks',ticks)

if __name__=='__main__': check(*sys.argv[1:])
