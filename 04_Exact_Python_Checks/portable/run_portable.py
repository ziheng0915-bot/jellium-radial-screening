"""Self-contained replay. Python 3.10+, stdlib, no optimization."""
import sys, os, subprocess, json, hashlib, shutil, tempfile, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
for stream in (sys.stdout,sys.stderr):
    stream.reconfigure(encoding='utf-8',errors='strict')
if not __debug__ or sys.version_info<(3,10):
    raise SystemExit('Python 3.10+ without -O required')
ROOT=Path(__file__).resolve().parent
PY=[sys.executable,'-X','utf8','-I','-S','-B']
TOKEN='验证：π ≥ √2 · −1 🧪'  # arbitrary text, not a mathematical statement
def invoke(args,cwd,**kw):
    return subprocess.run([*PY,*map(str,args)],cwd=cwd,capture_output=True,
                          encoding='utf-8',errors='strict',**kw)
def abort(q):
    print(q.stdout,end='',flush=True)
    print('unexpected child exit',q.returncode,file=sys.stderr,flush=True)
    print(q.stderr,end='',file=sys.stderr,flush=True)
    raise SystemExit(q.returncode or 1)
def probe(leaf):
    assert sys.flags.utf8_mode==1 and sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode
    assert sys.stdin.read()==TOKEN
    if not leaf:
        q=invoke([__file__,'leaf'],ROOT,input=TOKEN)
        if (q.returncode,q.stdout,q.stderr)!=(37,TOKEN+'出',TOKEN+'错'):
            abort(q)
        sys.stdout.write(q.stdout)
        sys.stderr.write(q.stderr)
    else:
        sys.stdout.write(TOKEN+'出')
        sys.stderr.write(TOKEN+'错')
    raise SystemExit(37)
def pin(name):
    out={}
    for line in (ROOT/name).read_text(encoding='ascii').splitlines():
        digest,n=line.split('  ')
        assert n not in out and not Path(n).is_absolute() and '..' not in Path(n).parts
        assert hashlib.sha256((ROOT/n).read_bytes()).hexdigest()==digest,n
        out[n]=digest
    return out
def launch(job):
    args,cwd,markers=job
    start=time.monotonic()
    q=invoke(args,cwd)
    print(Path(args[0]).name,'EXIT',q.returncode,'SECONDS',round(time.monotonic()-start,3),flush=True)
    if q.returncode:abort(q)
    print(q.stdout,end='',flush=True)
    if q.stderr:print(q.stderr,end='',file=sys.stderr,flush=True)
    for m in markers:
        assert any(line==m or line.startswith(m+' ') for line in q.stdout.splitlines()),m
def main():
    assert not sys.argv[1:]
    expected=pin('sources.sha256')
    files=set()
    for p in ROOT.rglob('*'):
        assert not p.is_symlink() and p.suffix.lower() not in ('.pyc','.zip'),p
        if p.is_file():files.add(p.relative_to(ROOT).as_posix())
    assert files==set(expected)|{'sources.sha256'}
    core=pin('core-witnesses.sha256')
    assert len(core)==26 and all(expected[n]==h and n.startswith('standalone/') for n,h in core.items())
    print('R74_IDENTICAL_CORE_PASS 26',sys.platform,sys.version,flush=True)
    env=dict(os.environ,LC_ALL='C',LANG='C',PYTHONIOENCODING='ascii',PYTHONUTF8='0')
    q=invoke([__file__,'relay'],ROOT,input=TOKEN,env=env)
    if (q.returncode,q.stdout,q.stderr)!=(37,TOKEN+'出',TOKEN+'错'):abort(q)
    print('R74_UTF8_PIPE_PASS',q.stdout,q.stderr,'expected exit',q.returncode,flush=True)
    cases=json.loads((ROOT/'case_matrix.json').read_bytes())
    assert len(cases)==6 and len({c['script'] for c in cases})==6
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)/'standalone'
        shutil.copytree(ROOT/'standalone',w)
        jobs=[([w/'verify_all.py'],w,['R71_STANDALONE_PASS']),
              ([w/'checks_obstructions.py'],w,['R71_OBSTRUCTIONS_PASS']),
              ([w/'analytic_checks.py'],w,['R71_ANALYTIC_ARITHMETIC_PASS']),
              ([w/'annulus_control.py'],w,['R72_REJECT_TENT_PEAK_EQUALITY','R72_ANNULUS_CONTROL_PASS']),
              ([w/'standalone_extras.py'],w,['R72_READER_CHECKS_PASS']+
                ['EXPECTED_REJECTION '+m for m in ('direction budget','far chord overspend','bulk depth','annulus count')]),
              ([ROOT/'sa4/isolate.py'],ROOT/'sa4',['R71_ISOLATION_AND_NEGATIVES_PASS 7','R71_STANDALONE_PASS'])]
        jobs += [([ROOT/c['script'],w],ROOT/'tests',c['markers']) for c in cases]
        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(launch,jobs))
    print('R74_PORTABLE_PASS',flush=True)
if __name__=='__main__':
    if sys.argv[1:] in (['relay'],['leaf']):probe(sys.argv[1]=='leaf')
    main()
