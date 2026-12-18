"""Independent pure-class dual floor. No physical or pure upper witness needed."""
import hashlib
import re
import subprocess
import sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
FLOOR = 1448091799880
SHA = "b24a710e78640515c8ea13c05732998f1b658a8a18bcffb72efb714c28f09bdc"
BOOT = """
import runpy,sys
for stream in (sys.stdout,sys.stderr):
    stream.reconfigure(encoding='utf-8',errors='strict')
assert __debug__ and sys.flags.isolated and sys.flags.no_site and sys.flags.dont_write_bytecode and sys.flags.utf8_mode
sys.path.append(sys.argv.pop(1))
sys.argv.pop(0)
runpy.run_path(sys.argv[0],run_name='__main__')
"""

def check(ok, message):
    if not ok:
        raise ValueError(message)

def job(inputs):
    name, *args = inputs
    proc = subprocess.run([sys.executable, '-X', 'utf8', '-I', '-S', '-B', '-c', BOOT,
                          str(ROOT), str(ROOT / ('sep_'+name+'.py')),
                          str(ROOT / 'sep_dual_witness.json'), *map(str,args)],
                          cwd=ROOT, capture_output=True, encoding='utf-8', errors='strict')
    if args == ['objective', FLOOR+1]:
        check(proc.returncode == 1 and proc.stderr.rstrip().endswith('ValueError: unsupported objective-floor ticks'),
              'one-tick control failed: '+proc.stderr[-500:])
        print('REJECT one-tick-overclaim exit 1',flush=True)
        return
    check(proc.returncode == 0, name+' failed: '+proc.stderr[-900:])
    print(name,'exit 0',flush=True)
    print(proc.stdout, end='',flush=True)
    if name == 'dual_controls':
        check(proc.stdout.count('REJECT ') == 8 and 'EIGHT TARGETED MUTATIONS REJECTED' in proc.stdout, 'mutation gate')
    else:
        pattern = 'PRODUCER CERTIFIED ticks ' if name=='dual' else 'Referee smoothed objective outward ticks '
        check(re.findall(pattern+r'(\d+)',proc.stdout) == [str(FLOOR if name == 'dual' else 1448091800000)], 'floor mismatch')
        if name=='taper':
            check('neutrality and objective supports '+str(FLOOR)+' witness SHA-256 '+SHA in proc.stdout,'referee gate')

        return int(re.findall(pattern+r'(\d+)',proc.stdout)[0])

def main():
    for stream in (sys.stdout,sys.stderr):
        stream.reconfigure(encoding='utf-8',errors='strict')
    check(__debug__ and sys.version_info >= (3,10),'Python 3.10+ without optimization required')
    rows=(ROOT/'sep_manifest.sha256').read_text(encoding='utf-8').splitlines()
    check(len(rows)==9,'manifest incomplete')
    for row in rows:
        digest, name = row.split('  ')
        check(Path(name).name==name and name.startswith('sep_') and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'source mismatch '+name)
    check(hashlib.sha256((ROOT/'sep_dual_witness.json').read_bytes()).hexdigest()==SHA,'witness mismatch')
    with ThreadPoolExecutor(max_workers=4) as pool:
        outputs = list(pool.map(job,[('dual','all',FLOOR), ('taper','gate',FLOOR),
                           ('dual_controls',), ('dual','objective',FLOOR+1)]))
    check(min(outputs[:2]) == FLOOR, 'common floor mismatch')
    print('PURE_LOWER_TICKS',FLOOR)
    print('R75_SEPARATION_PASS')
if __name__=='__main__':
    main()
