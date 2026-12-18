"""R71, compact physical lower bound. Python 3.10+, run: python -I -S -B verify_all.py
This entry point does not read old archives, prior numerical output or the outer verifier.
Analytical lemmas and scope conditions remain mathematical arguments, not Lean proofs.
"""
import sys
import os
from pathlib import Path
from fractions import Fraction as Q
from math import ceil
from time import monotonic
import hashlib
import json

if not __debug__ or sys.version_info < (3,10):
    raise SystemExit('Python 3.10+ without -O required')
if not (sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode):
    raise SystemExit('Use python -I -S -B verify_all.py')
HERE = Path(__file__).resolve().parent
# Module lookup: the interpreter's isolated standard library, then this directory.
# Reject Python-level network/process and off-tree file access. This is a
# reproducibility check for this code, not a hostile-code security sandbox.
STDLIB = tuple(Path(p).resolve() for p in sys.path if p and Path(p).is_dir()
               and Path(p).resolve()!=HERE)
def guard(event, args):
    if event.startswith(('socket.', 'subprocess.', 'os.exec', 'os.spawn','ctypes.dlopen')) or event in (
            'os.system','os.fork','os.posix_spawn','os.posix_spawnp','os.startfile'):
        raise PermissionError('offline: '+event)
    if event == 'open' and not isinstance(args[0],int):
        p = Path(os.fsdecode(args[0])).resolve()
        if not (p.is_relative_to(HERE) or any(p.is_relative_to(d) for d in STDLIB)):
            raise PermissionError('off-tree read: '+str(p))
        if 'site-packages' in p.parts or 'dist-packages' in p.parts or p.suffix.lower()=='.zip':
            raise PermissionError('third party / archive read: '+str(p))
        if args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):
            raise PermissionError('write attempt: '+str(p))

def enable_guard():
    assert not any('site-packages' in p.parts or 'dist-packages' in p.parts for p in STDLIB)
    sys.addaudithook(guard)
    # Look for actual denials, not merely the existence of the hook.
    for event,args in [('socket.__new__',()), ('subprocess.Popen',()),
                       ('open',(str(HERE.parent/'unused-outer-input'),'r',0))]:
        try: sys.audit(event,*args)
        except PermissionError: continue
        raise AssertionError('audit guard not active: '+event)
    if str(HERE) not in sys.path:
        sys.path.append(str(HERE))
    print('R71_OFFLINE_GUARD_ACTIVE',flush=True)

def digest(q):
    return hashlib.sha256((hex(q.numerator)+'/'+hex(q.denominator)).encode('ascii')).hexdigest()

def enclosure(pair,places=24):
    a,b=pair
    assert isinstance(a,Q) and isinstance(b,Q) and a<=b
    return [a*10**places//1,ceil(b*10**places)]

def run():
    start=monotonic()
    enable_guard()
    import stability, p5, screen, geometry, ledger
    st=stability.check_stability()
    assert len(st['prefixes'])==91 and st['depth']==7
    assert st['global_core']*screen.s < st['scaled_gate'] < st['bulk_core']*screen.s
    assert st['scale']==screen.s and st['lower']>st['upper']
    print('STABILITY 91 prefixes; global, bulk, scaled',st['global_core'],st['bulk_core'],st['scaled_gate'],flush=True)
    tariff=p5.check_p5()
    assert (tariff['cuts'],tariff['fees'],tariff['constant'])==(geometry.J,geometry.fees,geometry.const)
    assert geometry.D==st['scaled_gate']
    print('P5 angular caps and physical tariff agree',flush=True)
    r=ledger.check_ledger(screen.build(),st['bulk_core'])
    payment_names=('R60','outer','short')
    charges=[r[k] for k in payment_names]
    assert all(isinstance(v,Q) and v>0 for v in charges)
    assert tuple(c-sum(charges) for c in r['C0'])==tuple(r['C']), 'reused or missing payment'
    assert type(r['tick'])==int and r['tick']==ceil(r['C'][1]*10**12)
    assert Q(r['tick']-1,10**12)<r['C'][0]<=r['C'][1]<=Q(r['tick'],10**12)
    # Only here compare with the printed target; it was not used to generate the interval.
    assert r['tick']==1448053927420, 'mismatch with printed theorem'
    report={'tick':r['tick']}
    for k in ('C0','C'):
        report[k]=enclosure(r[k])
        report[k+'_48']=enclosure(r[k],48)
    for k in payment_names:
        report[k]=enclosure((r[k],r[k]))
        report[k+'_digest']=digest(r[k])
    print('R71_COMPARISON '+json.dumps(report,sort_keys=True),flush=True)
    print('R71_STANDALONE_SECONDS',round(monotonic()-start,3),flush=True)
    print('R71_STANDALONE_PASS',flush=True)
if __name__=='__main__':
    run()
