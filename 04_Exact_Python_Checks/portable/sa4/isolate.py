"""Reproduce the R71 verifier in a clean temporary directory; attack its mathematics.
No outer SHA manifest, no historical packages, no injected reference values in verify_all.py.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
from time import monotonic
from concurrent.futures import ThreadPoolExecutor
from math import ceil
import hashlib,sys,json,subprocess,shutil
if not __debug__ or sys.version_info<(3,10):raise SystemExit('Python 3.10+ without -O')
for stream in (sys.stdout,sys.stderr):stream.reconfigure(encoding='utf-8',errors='strict')
BASE=Path(__file__).resolve().parent
S=BASE.parent/'standalone'
G=json.loads((BASE/'gold.json').read_bytes())
def stamp(x):return hashlib.sha256((hex(x.numerator)+'/'+hex(x.denominator)).encode('ascii')).hexdigest()
def compare(out):
    compare_line,=[l for l in out.splitlines() if l.startswith('R71_COMPARISON ')]
    doc=json.loads(compare_line.split(' ',1)[1])
    assert doc['tick']==G['tick']
    for k,v in [('R60','REAL'),('outer','far'),('short','selected')]:
        x=Q(G[v])
        assert doc[k]==[x*10**24//1,ceil(x*10**24)] and doc[k+'_digest']==stamp(x),k
        print('REFERENCE',k,'exact reduced fraction MATCH',doc[k],flush=True)
    oldbase=tuple(map(Q,G['C0']))
    oldfinal=tuple(map(Q,G['compact70']))
    assert tuple(x-sum(Q(G[k]) for k in ['REAL','far','selected']) for x in oldbase)==oldfinal
    for k,old in [('C0',oldbase),('C',oldfinal)]:
        lo,hi=(Q(x,10**48) for x in doc[k+'_48'])
        assert old[0]<=lo<=hi<=old[1],(k,doc[k+'_48'],'not enclosed by reference')
        print('REFERENCE',k,'new E48 interval inside R70; E24',doc[k],flush=True)
    assert doc['tick']==ceil(oldfinal[1]*10**12)
    print('REFERENCE twelve-place ceiling MATCH',doc['tick'],flush=True)

def copy(tmp):
    work=Path(tmp)/'standalone'
    assert not any(Path(tmp).iterdir())
    for p in S.rglob('*'):
        assert not p.is_symlink() and p.suffix.lower() not in ('.pyc','.zip'),p
    shutil.copytree(S,work)
    return work

def run(cmd,work):
    start=monotonic()
    r=subprocess.run([sys.executable,'-X','utf8','-I','-S','-B',*cmd],cwd=work,capture_output=True,encoding='utf-8',errors='strict')
    return r,round(monotonic()-start,3)

def positive():
    with TemporaryDirectory(prefix='compact_71_') as tmp:
        work=copy(tmp)
        r,t=run(['verify_all.py'],work)
        print('CLEAN python -X utf8 -I -S -B verify_all.py','exit',r.returncode,'seconds',t,flush=True)
        print(r.stdout,end='',flush=True)
        if r.stderr:print(r.stderr,end='',file=sys.stderr,flush=True)
        if r.returncode:raise SystemExit(r.returncode)
        assert 'R71_OFFLINE_GUARD_ACTIVE' in r.stdout and r.stdout.splitlines()[-1]=='R71_STANDALONE_PASS'
        compare(r.stdout)

def negative(name):
    with TemporaryDirectory(prefix='mutation_71_') as tmp:
        work=copy(tmp)
        pre="""import sys
from pathlib import Path
from fractions import Fraction as Q
sys.path.append(str(Path.cwd()))
import verify_all
verify_all.enable_guard()
"""
        if name=='prefix':
            f=work/'data/stability_prefixes.csv'
            rows=f.read_text(encoding='ascii').splitlines()
            a,b=rows[-1].split(',');rows[-1]=a+','+str(int(b)+1)
            f.write_text('\n'.join(rows)+'\n',encoding='ascii')
            fn='import stability; stability.check_stability()'; expect='prefix witness'
        elif name=='global-as-bulk':
            fn="import stability; stability.check_stability(bulk_core=Q('.68'))"; expect='scaled bulk gate'
        elif name=='spectral-tail':
            f=work/'screen.py';s=f.read_text(encoding='utf8')
            key='    assert G[0]==M*D[0]*U[0] and G[-1]>0'
            assert s.count(key)==1
            f.write_text(s.replace(key,'    G[-1]=-abs(G[-1])\n'+key),encoding='utf8')
            fn='import screen; screen.spec()'; expect='G[-1]>0'
        elif name=='P5-jump':
            f=work/'data/geom_prices.json';d=json.loads(f.read_bytes())
            assert Q(d['jumps'][0])==Q('.93')
            d['jumps'][0]='.94';f.write_text(json.dumps(d),encoding='ascii')
            fn='import geometry; geometry.p5_checks()';expect='in p5_checks'
        elif name=='active-weight':
            f=work/'data/geom_g0.json';d=json.loads(f.read_bytes())
            i=next(i for i,x in enumerate(d['weights']) if x>0)
            d['weights'][i]=0;f.write_text(json.dumps(d),encoding='ascii')
            fn='import geometry; geometry.check_geometry()';expect='assert counts==Counter'
        elif name in ('double-close','stronger-tick'):
            # Invoke the formula directly, not the import/manifest checks. The positive
            # control is executed first on this very same witness in the same process.
            args=[('R60',G['REAL']),('outer',G['far']),('short',G['selected'])]
            pre+="import ledger\nC0=tuple(map(Q,"+repr(G['C0'])+"))\n"
            pre+="pay=tuple((k,Q(v)) for k,v in "+repr(args)+")\n"
            pre+="ledger.total(C0,pay,"+str(G['tick'])+")\nprint('CONTROL_TOTAL_OK',flush=True)\n"
            fn=("ledger.total(C0,pay+(('old_short',Q("+repr(G['old_close'])+")),))" if name=='double-close' else
                "ledger.total(C0,pay,"+str(G['tick']-1)+")")
            expect='in total'
        else:raise ValueError(name)
        r,t=run(['-c',pre+fn],work)
        if not (r.returncode==1 and 'R71_OFFLINE_GUARD_ACTIVE' in r.stdout and
                'AssertionError' in r.stderr and expect in r.stderr and
                ('CONTROL_TOTAL_OK' not in pre or 'CONTROL_TOTAL_OK' in r.stdout)):
            print(name,'unexpected child exit',r.returncode,file=sys.stderr,flush=True)
            print(r.stdout,end='',flush=True)
            print(r.stderr,end='',file=sys.stderr,flush=True)
            raise SystemExit(r.returncode or 1)
        return f'REJECT {name}: exit={r.returncode}, s={t}, {expect}, {r.stderr.splitlines()[-1][:120]}'
NAMES=['active-weight','P5-jump','spectral-tail','prefix','global-as-bulk','double-close','stronger-tick']
if __name__=='__main__':
    assert not sys.argv[1:]
    start=monotonic()
    positive()
    with ThreadPoolExecutor(max_workers=3) as pool:
        for msg in pool.map(negative,NAMES):print(msg,flush=True)
    print('R71_ISOLATION_AND_NEGATIVES_PASS',len(NAMES),'seconds',round(monotonic()-start,3),flush=True)
