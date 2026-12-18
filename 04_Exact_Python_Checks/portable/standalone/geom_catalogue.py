"""Catalogue reconstruction. R41 exact input parser and R48 enumeration.
Only the local input directory and prep call differ from the original snippets."""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm
from collections import Counter,defaultdict
import json,hashlib
H=(Path(__file__).resolve().parent/'data')
stage=H
from functools import cache
from pathlib import Path
from fractions import Fraction as F
import json
@cache
def options():
    a=json.loads((Path(__file__).resolve().parent/'data'/'geom_rates.json').read_text())
    return {int(F(r['u'])*1000):(F(r['Y']),tuple((F(b,10**5),F(9*w,80)) for b,w in zip(r['cutsE5'],r['rates20']))) for r in a}
def eligible40(u,row):
    a,b,A,c,k,m,g,*_=row
    return (u in options() and k==12 and F(a)>=F('1.075') and F(m)<=F('1.173')
        and F('1.08')<=F(A)<F(u,1000)<F(c)<=F('1.122'))

U=10**8
D=Q('.68269')
def need(q,message):
    if not q:raise ValueError(message)
def at(q,N):return sum(Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(N))
PL=16*at(5,60)-4*at(239,61); PH=16*at(5,61)-4*at(239,60)
def grid(x):
    y=Q(x)*U
    need(y.denominator==1,'off catalogue integer grid')
    return int(y)
rr=(H/'geom_winner.json').read_bytes()
assert hashlib.sha256(rr).hexdigest()=='ed2779cac88bf4819620d5a17d4853fdf2e3d90461fbbf375b8bb95db0905fde'
R=[tuple(map(Q,z[:7])) for z in json.loads(rr)['rows']]
RR=[tuple(grid(y) if j!=4 else int(y) for j,y in enumerate(r)) for r in R]
def prep(p):
    tables=json.loads((H/'geom_gates.json').read_text()) if (H/'geom_gates.json').exists() else {}
    tfile=(H/'geom_tags.csv').read_bytes()
    need(hashlib.sha256(tfile).hexdigest()=='07cbf6c98a5f1534bad02382b3c7e9fc85b212352ca58911c9fdb8ecbaadf909','tag digest')
    tags={}
    for line in tfile.decode('ascii').splitlines():
        i,g,u,T,Y=line.split(',')
        tags[(int(i),g,int(u))]=(int(T),int(Y))
    need(len(tags)==10624,'tag dimensions')
    shapes=Counter();raw=[]
    def add(i,cats,bs,w):
        need(type(i) is int and 0<=i<len(RR),'parent')
        raw.append((i,tuple(bs),Q(w)));shapes[cats]+=1
    wide={'a03wide','a03','joint'}; use=p['catalogue']
    need(use in {'a02','a03wide','a03','joint'},'catalogue mode')
    ten=set(map(grid,['1.0976','1.0978','1.098','1.0985','1.099','1.0995','1.100','1.1005','1.101','1.10159722']))
    def label(i,j,u,T,tight):
        g={3:'c',6:'g'}[j]
        t,Ynew=tags[(i,g,u)]
        need(T==t and T>0 and u<T,'cutpoint')
        a,b,A,c,k,m,G=RR[i]; m=m if j==3 else b
        expanded=j==6 and i>=437
        need(not expanded or use in wide,'wide g outside catalogue')
        need(k==12 and 107500000<=a and 105500000<=A<u<RR[i][j],'row gates')
        Y=176000000 if expanded else (172000000 if A>=108000000 else (175000000 if A>=107000000 else 178000000))
        if tight:
            need(tables.get('tight') is True,'tight Y not certified')
            Y=min(Y,Ynew)
        fees=[(T,Y,80*(4+(expanded and b>118750000)))]
        if expanded:
            need(b<=119000000 and G<=112900000,'wide g limit')
            fees=[(T,119000000,80*(4+(b>118750000))),(119000000,131000000,320),(131000000,148000000,400),(148000000,Y,320)]
        else:
            need(m<=117300000 and RR[i][j]<=112200000,'narrow gates')
            fees=[(T,132000000,320),(132000000,145000000,400),(145000000,Y,320)]
        need(all(x<y<=Y for x,y,w in fees),'fee segments')
        return [(u,RR[i][j],-80,g)]+[(x,y,w,g) for x,y,w in fees]
    seen=set()
    for flag in ['columns','tight']:
        for i,u,tc,tg,w in p.get(flag,[]):
            key=(flag,i,u,tc,tg)
            need(key not in seen,'duplicate column');seen.add(key)
            bs=[];need((tc is None and tg is None)==(u==0),'ordinary label')
            if tc is not None or tg is not None:
                need(use not in {'a02','a03wide'} or u in ten,'U out of scope')
            if tc is not None:bs+=label(i,3,u,tc,flag=='tight')
            if tg is not None:bs+=label(i,6,u,tg,flag=='tight')
            add(i,'both' if tc and tg else ('c' if tc else ('g' if tg else 'plain')),bs,w)
    for u,i,w in p.get('angular',[]):
        need(use=='joint' and eligible40(u,R[i]),'angular scope')
        Y,fees=options()[u]
        key=('angular',u,i);need(key not in seen,'duplicate angular');seen.add(key)
        cs=[(grid(x),int(320*c)) for x,c in fees]
        band=[(x,y,c,'angle') for (x,c),y in zip(cs,[y for y,c in cs[1:]]+[grid(Y)])]
        add(i,'angular',[(grid(Q(u,1000)),RR[i][3],-80,'angle')]+band,w)
    alts={(z['u'],z['theta']):z for z in json.loads((H/'geom_angle_variants.json').read_text())}
    for u,t0,i,w in p.get('angnew',[]):
        need((u,t0) in alts and use=='joint' and eligible40(u,R[i]),'new angle geometry scope')
        key=('angnew',u,t0,i);need(key not in seen,'duplicate new angular');seen.add(key)
        a=alts[(u,t0)];need(i in a['eligible'],'new angle parent')
        cs=[(b*1000,36*c) for b,c in zip(a['cutsE5'],a['rates20'])]
        band=[(x,y,c,'anew') for (x,c),y in zip(cs,[y for y,c in cs[1:]]+[grid(a['Y'])])]
        add(i,'angnew',[(grid(Q(u,1000)),RR[i][3],-80,'anew')]+band,w)
    for i,w in p.get('k13',[]):
        from geom_k13 import U0,front
        need(use=='joint' and i in U0 and i in tables.get('k13',[]),'k13 scope')
        key=('k13',i);need(key not in seen,'duplicate k13');seen.add(key)
        _,u,T,Y=front(i,U0[i])
        h=[T,123000000,138000000,150000000,Y]
        add(i,'k13',[(u,RR[i][3],-160,'13')]+[(x,y,160*j,'13') for x,y,j in zip(h,h[1:],[5,4,5,4])],w)
    need(raw and all(w>0 for i,c,w in raw),'weights')
    L=lcm(*(w.denominator for i,c,w in raw))
    by=defaultdict(int);extras=[]
    for i,c,w in raw:
        n=int(w*L);by[i]+=n
        extras.extend((a,b,t*n,h) for a,b,t,h in c)
    return L,by,extras,shapes
def enumerate_cols():
    out={'catalogue':'joint'};tag={};seq=[];encode=10**9
    for line in (stage/'geom_tags.csv').read_text().splitlines():
        i,g,u,T,Y=line.split(',')
        tag.setdefault((int(i),int(u)),{})[g]=int(T)
    def add(key,i,args):
        seq.append((i,key,args,[]));out.setdefault(key,[]).append([*args,encode+len(seq)-1])
    for i in range(len(RR)):add('columns',i,[i,0,None,None])
    for (i,u),a in sorted(tag.items()):
        for kind in ('columns','tight'):
            for sel in ('c','g','cg'):
                if set(sel)<=a.keys():add(kind,i,[i,u,*[a[j] if j in sel else None for j in 'cg']])
    for z in json.loads((stage/'geom_rates.json').read_text()):
        for i in z['eligible']:add('angular',i,[int(1000*Q(z['u'])),i])
    for z in json.loads((stage/'geom_angle_variants.json').read_text()):
        for i in z['eligible']:add('angnew',i,[z['u'],z['theta'],i])
    for i in range(66,71):add('k13',i,[i])
    assert len(seq)==31025
    L,by,ex,_=prep(out)
    assert L==1 and len(by)==477
    # Decode the signed band prices from a single exact pass; products stay separate.
    for l,r,v,h in ex:
        rate=round(Q(v,encode));j=v//rate-encode
        assert 0<=j<len(seq) and v==rate*(encode+j) and 0<abs(rate)<=800
        seq[j][-1].append((l,r,rate))
    return seq
