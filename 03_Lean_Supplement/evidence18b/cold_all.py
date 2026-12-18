"""Track A cold replay. Python >=3.10; no -O. See ColdEntry160.md."""
import argparse, csv, hashlib, io, json, os, re, shutil, stat, subprocess, sys, tempfile, time
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

def require(ok, why):
    if not ok:
        raise ValueError(str(why))

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read(p):
    require(p.is_file() and not p.is_symlink(), 'missing/unsafe file: '+str(p))
    return p.read_bytes()

def load(p):
    return json.loads(read(p))

def save(p, data):
    with p.open('x', encoding='utf-8') as f:
        json.dump(data, f, sort_keys=True, ensure_ascii=True, indent=2)
        f.write('\n')

def safe_name(s):
    p=PurePosixPath(s)
    require(p.parts and not p.is_absolute() and str(p)==s and '..' not in p.parts and
            not any(c in s for c in ':\\\r\n\t\0'), 'unsafe path: '+repr(s))
    return p

def check_source(p):
    require(not set(p.parts).intersection({'.lake','__pycache__','cache'}) and
            not p.name.lower().endswith(('.olean','.ilean','.olean.private','.olean.server',
            '.o','.a','.so','.dll','.pyc','.zip','.tar','.zst','.bc','.ir','.trace')),
            'forbidden source: '+str(p))

def inspect(data, delta=False):
    with ZipFile(io.BytesIO(data)) as z:
        names=set()
        files={}
        for item in z.infolist():
            require(item.orig_filename==item.filename,'NUL member')
            s=item.filename.removesuffix('/') if item.is_dir() else item.filename
            p=safe_name(s)
            require(s not in names and stat.S_IFMT(item.external_attr >> 16) in
                    (0, stat.S_IFDIR if item.is_dir() else stat.S_IFREG), 'duplicate/special: '+s)
            names.add(s)
            check_source(p)
            if delta and not item.is_dir():
                files[s]=z.read(item)
        if not delta:
            return
    pins={}
    for line in files.pop('SHA256SUMS').decode().splitlines():
        h,name=line.split('  ',1)
        require(name not in pins and re.fullmatch('[0-9a-f]{64}',h), 'invalid manifest: '+name)
        pins[name]=h
    require(set(files)==set(pins),'manifest difference: '+repr(sorted(set(files)^set(pins))))
    for name,b in files.items():
        require(digest(b)==pins[name],'delta checksum: '+name)
    return {s:b for s,b in files.items() if s.startswith('cold160/')}

def tree(root, source=False):
    require(root.is_dir() and not root.is_symlink(),root)
    out={}
    for p in sorted(root.rglob('*')):
        name=p.relative_to(root).as_posix()
        require(not p.is_symlink(),p)
        if source:
            check_source(safe_name(name))
        if p.is_dir(): continue
        out[name]=digest(read(p))
    return out

def regular_arg(s):
    p=Path(s)
    require('..' not in p.parts and not any(t in s for t in '\n\r:\0'), 'unsafe argument: '+s)
    require(not any(q.is_symlink() for q in (p,*p.parents)), 'symlink: '+s)
    return p.absolute()

def main():
    start=time.monotonic()
    require(__debug__ and sys.version_info>=(3,10), 'Python >=3.10 without -O required')
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    for key in ['ARCHIVE_DIR','R76_ZIP','ML','NEW_EMPTY_ROOT']:
        parser.add_argument(key)
    parser.add_argument('--mode',choices=['preflight','smoke','full'],default='full')
    parser.add_argument('--limit',type=int)
    parser.add_argument('--r160-sha256',default=os.environ.get('R160_SHA256',''))
    a=parser.parse_args()
    require((a.mode=='smoke' and a.limit is not None and a.limit>0) or
            (a.mode!='smoke' and a.limit is None), 'only smoke requires --limit N, N>0')
    require(re.fullmatch('[a-f0-9]{64}',a.r160_sha256), 'trusted --r160-sha256 or R160_SHA256 required')
    arc,r76,ml,new=[regular_arg(s) for s in (a.ARCHIVE_DIR,a.R76_ZIP,a.ML,a.NEW_EMPTY_ROOT)]
    require(not new.exists() and new.parent.is_dir(),'destination exists or parent missing: '+str(new))
    require(arc.is_dir() and ml.is_dir(),'missing archives or ML: '+str((arc,ml)))
    require(not new.is_relative_to(ml) and not new.is_relative_to(arc),'destination overlaps immutable input')
    lean=Path(shutil.which('lean') or 'missing-lean').resolve(strict=True)
    require(digest(read(lean))=='c1156e9f4acc159b36e18edf02b9dd8b1b6babdef6461c9c81851378ac854929','lean binary: '+str(lean))
    require(not new.is_relative_to(lean.parent.parent),'destination under toolchain')
    here=Path(__file__).resolve().parent
    tsv=read(here/'sources160.tsv')
    require(digest(tsv)=='0e26bdde649f37781375b60819b98efedb429f5ae0dce56d4da68d03830a08ed','source pins')
    rows=list(csv.DictReader(io.StringIO(tsv.decode()),delimiter='\t'))
    require([int(x['round']) for x in rows]==[76,*range(108,161)],'archive order')
    new.mkdir(mode=0o700)
    src=new/'source'
    project=src/'cold160'
    plan=new/'plan.json'
    objects=new/'objects'
    stages=new/'stages'
    stages.mkdir()
    for key in ('tmp','home'): (new/key).mkdir(mode=0o700)
    env={'PATH':str(lean.parent)+':/usr/bin:/bin','LANG':'C.UTF-8','LC_ALL':'C.UTF-8',
         'HOME':str(new/'home'),'TMPDIR':str(new/'tmp'),'PYTHONDONTWRITEBYTECODE':'1'}
    events=[]
    def run(label,script,*args,marker=None):
        log=stages/(label+'.log')
        t=time.monotonic()
        cmd=[sys.executable,'-I','-S','-B','-X','utf8',str(script),*map(str,args)]
        with log.open('xb') as f:
            rc=subprocess.run(cmd,cwd=new,env=env,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL).returncode
        events.append({'stage':label,'argv':cmd,'exit':rc,'seconds':round(time.monotonic()-t,3)})
        save(stages/(label+'.json'),events[-1])
        end=read(log)[-4000:].decode(errors='replace')
        require(rc==0 and (marker is None or any(x.split()[:1]==[marker] for x in end.splitlines())),
                f'{label} exit={rc} (expected {marker!r}); {log}\n{end}')
        print('stage',label,'OK',events[-1]['seconds'],'s',flush=True)
    with tempfile.TemporaryDirectory(dir=new/'tmp') as temp:
        tmp=Path(temp)
        files=[]
        for row in rows:
            n=int(row['round'])
            name=row['filename']
            path=r76 if n==76 else arc/name
            data=read(path)
            if n==160: row['sha256']=a.r160_sha256
            require(digest(data)==row['sha256'],'source digest: '+str(path))
            if n==76:
                with ZipFile(io.BytesIO(data)) as z:
                    require(digest(z.read('separation/sep_dual_witness.json'))==
                            'b24a710e78640515c8ea13c05732998f1b658a8a18bcffb72efb714c28f09bdc','R76 witness')
                continue
            if n==160:
                overlay=inspect(data,True)
                require(overlay['cold160/cold_all.py']==read(Path(__file__).resolve()) and
                        overlay['cold160/sources160.tsv']==tsv,'entry must match pinned archive')
                break
            inspect(data)
            snapshot=tmp/name
            snapshot.write_bytes(data)
            files.append(snapshot)
        save(new/'inputs.json',rows)
        with ZipFile(files[-1]) as z:
            assembler=tmp/'assemble159.py'
            assembler.write_bytes(z.read('mapping159/assemble159.py'))
        run('assemble159',assembler,*files,src,marker='R159_ASSEMBLY_PASS')
    run('historical',src/'mapping159/preflight159.py',src,ml,marker='R159_SOURCE_PREFLIGHT_PASS')
    require(not project.exists(),'cold160 collision')
    for name,b in overlay.items():
        p=src/name
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('xb') as f: f.write(b)
    original=tree(src,True)
    save(new/'source-hashes.json',original)
    run('coverage',project/'coverage.py',src,'--output',plan,marker='R160_COVERAGE_PASS')
    module_plan=load(plan)
    order=module_plan['order']
    require(order and len(set(order))==len(order),'invalid order')
    ph=digest(read(plan))
    if a.mode=='smoke': require(a.limit<len(order),'smoke must be a strict prefix')
    checks=project/'checks.json'
    check_plan=load(checks)
    ids=[x['id'] for x in check_plan['checks']]
    auxiliary={module_plan['modules'][k]['path'] for k in module_plan['checks']}
    scheduled=[x['source'] for x in check_plan['checks'] if x['kind']=='lean']+list(check_plan['setup'])
    require(len(set(scheduled))==len(scheduled) and set(scheduled)==auxiliary,
            'auxiliary coverage mismatch: '+repr(sorted(auxiliary^set(scheduled))))
    require(ids and len(set(ids))==len(ids),'invalid check plan')
    run('checks_preflight',project/'cold_checks.py',src,r76,ml,objects,checks,new/'checks_preflight',
        '--preflight',marker='CHECKS160_PREFLIGHT_PASS')
    pre=load(new/'checks_preflight/checks_report.json')
    require(pre['mode']=='preflight' and pre['success'] is True and pre['expected']==len(ids),'check preflight')
    opts={'preflight':['--preflight'],'smoke':['--limit',a.limit],'full':[]}[a.mode]
    run('compile',project/'cold_compile.py',src,ml,plan,objects,new/'compile',*opts)
    result=load(new/'compile/compile-result.json')
    status={'preflight':'PREFLIGHT_COMPLETE','smoke':'PREFIX_COMPLETE','full':'COMPILE_COMPLETE'}[a.mode]
    expected=[] if a.mode=='preflight' else order[:a.limit]
    require(result['status']==status and result['count']==len(expected) and result['order']==expected
            and result['plan_sha256']==ph,'compiler reported different plan or execution')
    if a.mode=='full':
        require(digest(read(r76))==rows[0]['sha256'],'R76 changed')
        run('checks',project/'cold_checks.py',src,r76,ml,objects,checks,new/'checks',marker='CHECKS160_FULL_PASS')
        cr=load(new/'checks/checks_report.json')
        require(cr['mode']=='full' and cr['success'] is True and cr['expected']==cr['executed']==len(ids)
                and [x['id'] for x in cr['runs']]==ids,'incomplete or reordered checks')
        for rec in cr['runs']:
            require(rec['success'] is True and rec['exit']==0 and
                    digest(read(new/'checks'/safe_name(rec['log'])))==rec['log_sha256'],rec['id'])
    # Check physical files independently, after any proof-consuming checks.
    ledger=read(new/'compile/modules.jsonl')
    require(digest(ledger)==result['ledger_sha256'],'module ledger changed')
    records=[json.loads(line) for line in ledger.splitlines()]
    latest=max((module_plan['modules'][k]['round'] for k in expected),default=0)
    count_overlay=29 if latest>=130 else 1 if latest>=119 else 0
    require(len(result['overlay'])==count_overlay and set(result['objects'])==set(expected),
            'module domain mismatch')
    require(len(records)==count_overlay+len(expected) and
            [r['module'] for r in records[count_overlay:]]==expected and
            {r['module'] for r in records[:count_overlay]}==set(result['overlay']),'incomplete module ledger')
    for i,row in enumerate(records):
        name=row['module']
        layer='overlay' if i<count_overlay else 'project'
        target=objects/layer/safe_name(name.replace('.','/')+'.olean')
        require(target.resolve()==target and target.stat().st_nlink==1 and
                row['rc']==0 and row['layer']==layer and row['bytes']==target.stat().st_size>0 and
                digest(read(target))==row['olean_sha256']==result['overlay' if layer=='overlay' else 'objects'][name]
                and digest(read(new/'compile'/safe_name(row['log'])))==row['log_sha256'],'object or log mismatch: '+name)
        if layer=='project':
            m=module_plan['modules'][name]
            require(row['flags']==m['flags'] and row['source_sha256']==m['sha256'] and
                    Path(row['cwd'])/row['src']==src/m['path'],'compile command mismatch: '+name)
    if a.mode=='preflight': require(not objects.exists(),'objects from preflight')
    require(digest(read(plan))==ph and tree(src,True)==original,'plan or sources changed')
    journal={k:tree(new/k) for k in ('stages','compile','checks_preflight','checks') if (new/k).exists()}
    receipt={'mode':a.mode,'stages':events,'journal':journal,'plan_sha256':ph,
             'sources_sha256':digest(read(new/'source-hashes.json')),'inputs_sha256':digest(read(new/'inputs.json')),
             'planned':len(order),'compiled':len(expected),'checks_planned':len(ids),
             'checks_executed':len(ids) if a.mode=='full' else 0,'seconds':round(time.monotonic()-start,3)}
    save(new/'receipt.json',receipt)
    print('receipt SHA-256',digest(read(new/'receipt.json')),flush=True)
    print({'preflight':'R160_PREFLIGHT_PASS','smoke':'R160_SMOKE_PASS','full':'R160_COLD_FULL_PASS'}[a.mode],flush=True)

if __name__=='__main__':
    try: main()
    except Exception as e:
        print('R160_STOP:',type(e).__name__,str(e),file=sys.stderr)
        sys.exit(1)
