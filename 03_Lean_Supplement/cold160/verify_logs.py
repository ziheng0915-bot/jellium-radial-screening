"""Read-only post-run integrity check. This does not replay proofs or grant cold success."""
import argparse, hashlib, json, sys
from pathlib import Path

def require(ok,why):
    if not ok: raise ValueError(why)

def sha(p):
    require(p.is_file() and not p.is_symlink(),str(p))
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('root',type=Path)
    ap.add_argument('--receipt-sha256',help='digest recorded independently from driver stdout')
    a=ap.parse_args()
    root=a.root
    p=root/'receipt.json'
    h=sha(p)
    if a.receipt_sha256: require(h==a.receipt_sha256,'receipt hash')
    receipt=json.loads(p.read_bytes())
    mode=receipt['mode']
    require(mode in ('preflight','smoke','full'),'invalid mode')
    dirs={'stages','compile','checks_preflight'}
    if mode=='full': dirs.add('checks')
    require(set(receipt['journal'])==dirs,'journal set')
    for key in sorted(dirs):
        r=root/key
        require(r.is_dir() and not r.is_symlink(),str(r))
        paths={}
        for q in r.rglob('*'):
            require(not q.is_symlink(),str(q))
            if not q.is_dir(): paths[q.relative_to(r).as_posix()]=sha(q)
        expected=receipt['journal'][key]
        require(bool(expected),'empty '+key)
        for rel in sorted(expected.keys()|paths.keys()):
            require(expected.get(rel)==paths.get(rel),'journal mismatch: '+key+'/'+rel)
    for filename,field in [('plan.json','plan'),('inputs.json','inputs'),('source-hashes.json','sources')]:
        require(sha(root/filename)==receipt[field+'_sha256'],filename)
    require(all(item['exit']==0 for item in receipt['stages']),'stage failure')
    print('R160_LOG_INTEGRITY_OK',mode,h,'(not a proof replay)')
if __name__=='__main__':
    try: main()
    except Exception as e:
        print('R160_STOP:',type(e).__name__,str(e),file=sys.stderr)
        sys.exit(1)
