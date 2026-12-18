#!/usr/bin/env python3
"""Read-only verifier / manifest generator for R160's public dependencies only."""
import argparse, hashlib, json, os, platform, shutil, subprocess, sys, time
from pathlib import Path, PurePosixPath

K = Path(__file__).resolve().parent
PIN = "2fa16d589c74e8ef864943916078fb9e43fcfb11c470e0e747209d331b591fbd"
PUBLIC_ROWS_PIN = "2cf16d6b3fb19419dac4d9ef084032b59eb0632d61bd0783c6fd4ff01a237b85"

def need(ok, why):
    if not ok:
        raise ValueError(why)

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def jsonfile(p):
    return json.loads(p.read_bytes())

def safe(p, name):
    q = PurePosixPath(name)
    need(not q.is_absolute() and '..' not in q.parts, 'unsafe relative path')
    n = p.joinpath(*q.parts)
    need(n.resolve() == n and n.is_file(), f'missing/indirect {name}')
    return n

def object_tree(root, namespace, expected, allowed):
    need(root.resolve() == root, f'indirect public root {namespace}')
    paths = []
    for p in root.rglob('*'):
        need(not p.is_symlink(), f'public symlink {namespace}/{p.relative_to(root)}')
        if p.suffix == '.olean':
            name = p.relative_to(root).as_posix()
            need(name in allowed and p.is_file(), f'unexpected/malformed {namespace}/{name}')
            paths.append(p)
    need(len(paths) == len(allowed), f'missing {namespace}: {str(sorted(allowed - {p.relative_to(root).as_posix() for p in paths})[:12])}')
    h = hashlib.sha256()
    rows = []
    for p in sorted(paths):
        name = p.relative_to(root).as_posix()
        d = sha(p)
        h.update(name.encode() + b'\0' + d.encode() + b'\n')
        rows.append((namespace, name, str(p.stat().st_size), d))
    need(h.hexdigest() == expected, f'public olean tree mismatch {namespace}')
    return rows

def capture(lean, ml, allowed):
    need(platform.system() == 'Linux' and platform.machine() == 'x86_64','Linux x86_64 required')
    need(sha(K/'toolchain160.json') == PIN,'public pin file')
    pin = jsonfile(K/'toolchain160.json')
    need(lean.name == 'lean' and lean.parent.name == 'bin', 'pass actual bin/lean')
    lib = lean.parent.parent/'lib/lean'
    for p in (lean, ml, lib, Path.cwd()):
        need(p.is_absolute() and p.resolve() == p and not any(c in str(p) for c in ':\n\r'),'indirect/ambiguous path')
    need(lean.is_file() and sha(lean) == pin['lean_binary_sha256'], 'wrong Lean binary')
    env = dict(PATH=str(lean.parent)+':/usr/bin:/bin', LANG='C.UTF-8', LC_ALL='C.UTF-8')
    def offline(*args):
        p = subprocess.run(['/usr/bin/unshare','-Urn','--', *map(str,args)], env=env,
                           cwd='/', capture_output=True, text=True, timeout=15)
        need(p.returncode == 0, f'isolation/command failure rc={p.returncode}: {p.stderr.strip()}')
        return p.stdout.strip()
    offline('/bin/true')
    lock = safe(ml,'lake-manifest.json')
    need(sha(lock) == sha(K/'mathlib-manifest.lock.json') == pin['mathlib_lock_sha256'],'Mathlib lock')
    need(safe(ml,'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.16.0','Mathlib lean-toolchain')
    rows = []
    for n,d in pin['shared'].items():
        f = safe(lib,n)
        need(sha(f) == d, f'wrong Lean shared library {n}')
        rows.append(('shared',n,str(f.stat().st_size),d))
    scopes = [('std',lib,pin['std']), ('Mathlib',ml/'.lake/build/lib',pin['mathlib_build_sha256'])]
    pkgs = jsonfile(lock)['packages']
    for p,x in zip(pkgs,pin['public_packages'],strict=True):
        n=x['package']
        need((n,x['rev']) == (p['name'],p['rev']),f'package pin {n}')
        need((ml/'.lake/packages'/n).is_dir() and (ml/'.lake/packages'/n).resolve() == ml/'.lake/packages'/n,f'package root {n}')
        scopes.append((n,ml/'.lake/packages'/n/'.lake/build/lib',x['oleans']))
    need(set(allowed).issubset({x[0] for x in scopes}),'unknown manifest scope')
    for n,root,d in scopes:
        rows.extend(object_tree(root,n,d,allowed.get(n,set())))
    need(sha(K/'sources.tsv') == '7c328343d1e629aa2eeb5dbb3ca9d8c370bfc913e189af158f99950fd5779d22','R163 extracted public sources list')
    sources = (K/'sources.tsv').read_text().splitlines()[1:]
    need(len(sources) == 87,'public source count')
    for line in sources:
        n,d = line.split('\t')
        need(sha(safe(ml,n)) == d,f'public source {n}')
    need(sha(K/'public_extra130.json') == pin['extras'],'extras lock')
    overlays={pin['overlay119']['module']:pin['overlay119'],**jsonfile(K/'public_extra130.json')}
    need(len(overlays) == 29,'overlay count')
    src=dict(line.split('\t') for line in sources)
    for n, o in overlays.items():
        prefix=n.replace('.','/')
        need(src.get(prefix+'.lean') == o['source'],f'overlay source pin {n}')
        target=ml/'.lake/build/lib'/(prefix+'.olean')
        need(not target.exists() and not target.is_symlink(), f'overlay shadow {n}')
    need(offline(lean,'--version') == pin['lean_version'],'Lean version')
    need(Path(offline(lean,'--print-prefix')).resolve() == lean.parent.parent,'Lean prefix')
    return rows

def parse(p):
    lines=p.read_text().splitlines()
    need(lines and lines.pop(0) == 'scope\tpath\tbytes\tsha256','bad manifest header')
    rows=[tuple(l.split('\t')) for l in lines]
    need(all(len(r)==4 for r in rows) and len({r[:2] for r in rows}) == len(rows),'ambiguous manifest')
    return rows

def diff(expect, actual):
    a,b=({r[:2]:r[2:] for r in rows} for rows in (expect,actual))
    return dict(missing=sorted(a.keys()-b.keys()), extra=sorted(b.keys()-a.keys()),
                changed=sorted(k for k in a.keys() & b.keys() if a[k]!=b[k]))

def main():
    need(__debug__ and sys.version_info >= (3,10),'Python 3.10+ and no -O')
    s=argparse.ArgumentParser(description=__doc__)
    g=s.add_subparsers(dest='mode',required=True)
    for mode in ('verify','emit','inspect'):
        p=g.add_parser(mode)
        p.add_argument('--lean',type=Path,required=True)
        p.add_argument('--mathlib',type=Path,required=True)
        p.add_argument('--expected',type=Path,default=K/'public-objects.tsv')
        p.add_argument('--new',type=Path,help='optional check of prospective cold output path; does not create it')
    p=g.add_parser('diff')
    p.add_argument('expected',type=Path)
    p.add_argument('observed',type=Path)
    a=s.parse_args()
    if a.mode=='diff':
        out=diff(parse(a.expected),parse(a.observed))
        print(json.dumps(out,ensure_ascii=False))
        return int(any(out.values()))
    start=time.monotonic()
    lean,ml=a.lean.absolute(),a.mathlib.absolute()
    if a.new:
        n=a.new.absolute()
        need(n == n.resolve() and not n.exists() and n.parent.is_dir() and not any(c in str(n) for c in ':\n\r'), 'output path must be fresh with real parent')
        need(all(not n.is_relative_to(p) and not p.is_relative_to(n) for p in (ml,lean.parent.parent)),'output overlaps public inputs')
        print(f'output_parent_free_bytes={shutil.disk_usage(n.parent).free}',file=sys.stderr)
    need(sha(a.expected) == PUBLIC_ROWS_PIN,'R163 public object reference list')
    expected=parse(a.expected)
    allowed={}
    for scope,path,*_ in expected:
        if scope != 'shared':
            allowed.setdefault(scope,set()).add(path)
    if a.mode == 'inspect':
        # Diagnostic only; never open payload bytes for unexpected paths.
        lib=lean.parent.parent/'lib/lean'
        roots={'std':lib,'shared':lib,'Mathlib':ml/'.lake/build/lib'}
        for x in jsonfile(K/'toolchain160.json')['public_packages']:
            n=x['package']; roots[n]=ml/'.lake/packages'/n/'.lake/build/lib'
        rows=[]
        for scope,root in roots.items():
            need(root == root.resolve(),f'indirect root {scope}')
            wanted={r[1] for r in expected if r[0]==scope}
            candidates=[root/n for n in wanted] if scope=='shared' else root.rglob('*')
            for f in candidates:
                if scope!='shared' and f.is_symlink():
                    raise ValueError(f'symlink in {scope}/{f.relative_to(root)}')
                if scope!='shared' and f.suffix!='.olean':
                    continue
                name=f.relative_to(root).as_posix()
                if f.is_symlink():
                    raise ValueError(f'symlink in {scope}/{name}')
                if name not in wanted:
                    rows.append((scope,name,'UNREAD','UNREAD'))
                elif f.is_file():
                    rows.append((scope,name,str(f.stat().st_size),sha(f)))
        out=diff(expected,rows)
        print(json.dumps(out,ensure_ascii=False,indent=2))
        print('diagnostic only; no scope digest/Lean verdict',file=sys.stderr)
        return int(any(out.values()))
    rows=capture(lean,ml,allowed)
    need(not any(diff(expected,rows).values()),'object row/path/size/SHA mismatch')
    if a.mode=='emit':
        print('scope\tpath\tbytes\tsha256')
        for r in rows:
            print('\t'.join(r))
    print(f'R163_PUBLIC_PREFLIGHT_OK public_objects={len(rows)-4} libs=4 public_sources=87 overlays=29 python={platform.python_version()} elapsed_s={time.monotonic()-start:.3f} cold_full=not_run',file=sys.stderr)
    return 0

if __name__=='__main__':
    try:
        raise SystemExit(main())
    except (OSError,ValueError,subprocess.SubprocessError,KeyError) as e:
        print(f'R163_PUBLIC_PREFLIGHT_FAIL: {e}',file=sys.stderr)
        raise SystemExit(1)
