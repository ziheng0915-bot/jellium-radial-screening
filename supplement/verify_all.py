"""Offline reconstruction of a strict separation by two verification paths."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
DATA = ROOT/'data'
PHYSICAL = DATA/'physical_screen168.json'
DUAL = DATA/'dual_witness.json'
HASHES = {
    'physical_screen168.json': '36f3ad41d0ecf18381f117c5c16b51bdd9d5e14bda49f9848cdf0101d52c1d94',
    'dual_witness.json': 'b24a710e78640515c8ea13c05732998f1b658a8a18bcffb72efb714c28f09bdc',
    'pure_2pt_screen.json': '04a54930b45e4079840f9b2ed1dc3c2b240fe8f5925d3cbea5327f28eedbde30',
    'pure_base.json': 'b63a42ad59fa61e31aa93d28d39415a4890756287598ad4f875b239deb537c30',
    'cap_inequalities.json': '325a2d1ee608f27ee27ac4061f147df0db19f867566a8375a6e4abb8f26fc9fe',
    'cap_polynomials.json': 'b8cc18602b0c37b2f972748bf1a974f06f131528b27ca7a2b5d290d0bde1c0ba',
}

def check(ok, message):
    if not ok: raise ValueError(message)

def replay(job):
    label, script, args, marker, reject = job
    # Each independent engine receives only this distribution and standard paths.
    env={k:v for k,v in os.environ.items() if not k.startswith('PYTHON')}
    p=subprocess.run([sys.executable,'-E','-s','-S','-B',str(ROOT/script),*map(str,args)],
                     capture_output=True,text=True,env=env,cwd=ROOT)
    if reject:
        check(p.returncode!=0 and re.search(marker,p.stderr.splitlines()[-1] if p.stderr else ''),label+': wrong rejection: '+p.stderr[-1600:])
        return label, None
    check(p.returncode==0,label+' failed:\n'+p.stderr[-2000:])
    m=re.search(marker,p.stdout)
    check(m is not None,label+': missing proof output: '+p.stdout[-1000:])
    return label,int(m.group(1)) if m.groups() else None

def gate(physical,dual,pure):
    check(all(type(x) is int for v in (physical,dual,pure) for x in v),'noninteger endpoint')
    check(len(physical)==len(dual)==len(pure)==2,'both certificates required')
    check(max(dual)<=min(pure),'cross-engine dual/pure contradiction')
    # Use the weaker of the two certified numbers, never the stronger.
    upper=max(physical); lower=min(dual); comparison=max(pure)
    check(lower<=comparison,'inconsistent pure comparison')
    check(lower>upper,'strict separation not certified')
    return upper,lower,comparison,lower-upper

def verify_manifest():
    manifest=ROOT/'SHA256SUMS'
    check(manifest.is_file(),'missing SHA256SUMS')
    expected={}
    for line in manifest.read_text(encoding='utf-8').splitlines():
        if not line.strip(): continue
        digest,rel=line.split(None,1)
        expected[rel.strip()]=digest.strip()
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and p.name!='SHA256SUMS' and '__pycache__' not in p.parts}
    check(set(expected)==actual,'manifest file list mismatch')
    for rel,digest in expected.items():
        check(hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==digest,'source/data hash mismatch: '+rel)

def main():
    check(__debug__,'verification requires Python without -O')
    t=time.perf_counter()
    verify_manifest()
    check(set(HASHES)=={f.name for f in DATA.iterdir()},'unexpected or missing data')
    for name,digest in HASHES.items():
        check(hashlib.sha256((DATA/name).read_bytes()).hexdigest()==digest,'data hash mismatch: '+name)
    jobs=[
        ('physical rays','referee/radial.py',[PHYSICAL],r'PASS independent physical finite intervals',False),
        ('physical angles','referee/geometry.py',[PHYSICAL],r'PASS primal spectrum closed ray',False),
        ('dual producer','producer/dual.py',[DUAL,'all',1448091799880],r'PRODUCER CERTIFIED ticks (\d+)',False),
        ('dual referee','referee/taper.py',[DUAL,'gate',1448091799880],r'Referee smoothed objective outward ticks (\d+)',False),
        ('physical producer','producer/physical.py',[PHYSICAL],r'Physical producer upper ticks (\d+)',False),
        ('physical referee','referee/scaling.py',[PHYSICAL,'1000048676981/1000000000000',1448089485043],r'C_MB upper ticks (\d+)',False),
        ('pure producer','producer/pure.py',[],r'PURE_STEP_CERTIFIED (\d+)',False),
        ('pure referee','referee/pure.py',[],r'upper ticks (\d+)',False),
        ('dual mutations','producer/dual_controls.py',[DUAL],r'EIGHT TARGETED MUTATIONS REJECTED',False),
        ('band mutation','producer/physical.py',[PHYSICAL,'bad-band'],r'band outside imported Tammes hypotheses',True),
        ('cap mutation','producer/physical.py',[PHYSICAL,'bad-cap'],r'unsafe weighted star count',True),
        ('ceiling mutation','producer/physical.py',[PHYSICAL,'bad-ceiling'],r'false outward ceiling',True),
        ('pure mutation','producer/pure.py',['--negative-step'],r'new pure Fourier price goes negative',True),
        ('pure ceiling mutation','producer/pure.py',['--negative-ceiling'],r'unproved pure ceiling',True),
    ]
    with ThreadPoolExecutor(max_workers=8) as pool:
        r=dict(pool.map(replay,jobs))
    for args in [([10,10],[10,11],[12,12]),([10],[11,11],[12,12]),([10,10],[13,13],[12,12]),([10,5],[11,30],[12,13])]:
        try: gate(*args)
        except ValueError: pass
        else: raise ValueError('gate accepted a negative control')
    upper,lower,comparison,margin=gate(*[[r[key+' producer'],r[key+' referee']] for key in ('physical','dual','pure')])
    check((upper,lower,comparison,margin)==(1448089485043,1448091799880,1448106254110,2314837),'published endpoint mismatch')
    print('Physical upper / dual lower / pure upper (ticks of 10^-12):',upper,lower,comparison)
    print('Negative controls: 8 dual, 3 physical, 2 pure, 4 gate: PASS')
    print(f'Separation margin: {margin:+,} ticks')
    print('STRICT_SEPARATION_PROVED: True')
    print(f'Elapsed seconds: {time.perf_counter()-t:.2f}')

if __name__=='__main__': main()
