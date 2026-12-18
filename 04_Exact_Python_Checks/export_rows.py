"""R74 active ordinary map. Usage: python -I -S -B export_rows.py standalone output.json
Exact rational chord checks adapted from the R73 geometry referee regression.
"""
import sys,json
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,ceil
if not __debug__ or sys.version_info<(3,10): raise SystemExit('Python 3.10+ without -O')
base=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(base))
import geom_catalogue as cat, geometry as geo
unit=10**8
def box(x):
    n=10**24
    j=isqrt(x.numerator*n*n//x.denominator)
    assert F(j,n)**2<=x<F(j+1,n)**2
    return F(j,n),F(j+1,n)
sqlo,sqhi=box(F(5))
d,h13,h14=map(F,['.68269','.542636486829','.563950300360'])
raw,u,cost=geo.check_geometry()
events=defaultdict(int); rows=[]; active=set(); sums=0
weights=geo.read('g0'); cols=cat.enumerate_cols()
angular={(a['u'],a['theta']):a for a in geo.read('angle_variants')}
counts=Counter()
for pos,(addr,f) in enumerate(zip(weights['idx'],weights['weights'],strict=True)):
    if not f:continue
    assert addr not in active and f>0
    active.add(addr)
    i,key,args,extra=cols[addr]
    a,b,A,c,k,m,g=cat.R[i]
    aa,bb,AA,cc,kk,mm,gg=cat.RR[i]
    h=h13 if k==12 else h14
    assert d<A<a<m<=b and A<c<=g<b and (k==12 or k==13 and m==b and c==g)
    assert a>h*b
    for X,Y,t,H in [((a,m),(a,m),c,h),((a,m),(m,b),g,h),((m,b),(m,b),g,h14)]:
        for x in X:
            for y in Y: assert x*x+y*y-t*t<2*x*y*H
    W=b*b-a*a
    assert 0<W<d*d
    assert b*b-A*A/4+(W/A)**2+W**2/(4*a*a-g*g)<A*A
    common=[(68269000,92000000,3200),(92000000,100000000,2880),
            (100000000,AA,1760),(AA,cc,400),(AA,gg,400),(aa,bb,-160),(aa,mm,-160)]
    changes=[]; expected=[]
    branch='plain'+str(kk)
    if key=='angnew':
        U,theta,j=args
        assert j==i and k==12 and cat.eligible40(U,cat.R[i])
        v=angular[U,theta]
        assert i in v['eligible'] and F(v['Y'])==F('1.72')
        cuts=[1000*n for n in v['cutsE5']]+[172000000]
        band=[(lo,hi,36*t) for lo,hi,t in zip(cuts[:-1],cuts[1:],v['rates20'],strict=True)]
        expected=[(U*100000,cc,-80)]+band
        changes.append(dict(label='c',rule='angular',thetaE3=theta,ellE8=109500000,
                       MstarE8=117300000,uE8=109000000,rates20=v['rates20'],
                       add_discount=expected[0],replace_single_chord_with=band))
        branch='angular'
    else:
        if key=='k13':
            assert addr==31022 and i==68 and k==13
            U=F('1.075'); labels='cg'; branch='special13'
        else:
            assert key in ('columns','tight') and args[0]==i
            U=F(args[1],unit)
            labels=('c' if args[2] else '')+('g' if args[3] else '')
            if not U: assert not labels and not extra
            else:
                assert k==12 and U>=F('1.0976') and labels
                branch=key+'-'+labels+('-wide' if i>=437 and 'g' in labels else '')
        for label in labels:
            if k==13 and label=='g':continue # both labels are explicitly priced together
            wide=label=='g' and i>=437
            M,t=(m,c) if label=='c' else (b,g)
            assert A<U<t
            ell=F('1.099' if wide else '1.120')
            cap=F('1.17965' if k==13 else '1.1875' if wide else '1.173')
            assert M<=cap
            lo,hi=(v+h*M for v in box(U*U-(1-h*h)*M*M))
            assert ell<lo<hi<M
            def chord(l):return M*M-(U/2+(M*M-l*l)/(2*U))**2
            T=box(chord(lo)*(5-sqhi)/2)[0]*unit//1
            assert T==box(chord(hi)*(5-sqlo)/2)[1]*unit//1
            assert T>=(118900000 if k==13 else 117670000 if wide else 118200000)
            H=M*M-U*U/4
            x=1-A*A/(2*H)
            assert (sqhi-1)/4<x<F(1,2) and (M*M-ell*ell)*(1/(4*ell*ell-t*t)+1/U**2)<1-x
            y2=16*H*x*x*(1-x*x)
            Y=ceil(box(y2)[1]*unit)
            assert (Y-1)**2<unit*unit*y2<=Y**2
            if key=='columns':
                ceiling=176000000 if wide else 172000000 if A>=F('1.08') else 175000000 if A>=F('1.07') else 178000000
                assert Y<=ceiling
                Y=ceiling
            if k==13:cuts,rates=[123,138,150],[5,4,5,4]
            elif wide:cuts,rates=[119,131,148],[4,4,5,4]
            else:cuts,rates=[132,145],[4,5,4]
            edges=[T]+[v*10**6 for v in cuts]+[Y]
            rate=160 if k==13 else 80
            discount=(int(U*unit),int(t*unit),-rate)
            band=[(p,q,rate*j) for p,q,j in zip(edges[:-1],edges[1:],rates,strict=True)]
            expected.extend([discount]+band)
            changes.append(dict(label='c+g' if k==13 else label,
              rule='special13' if k==13 else 'wide' if wide else 'ordinary',
              ellE8=int(ell*unit),MstarE8=int(cap*unit),uE8=107100000 if k==13 else 109760000,
              add_discount=discount,add_chord_fees=band,J=rates,
              upper='fixed' if key=='columns' else 'replace_fixed_by_rounded' if key=='tight' else 'rounded'))
    assert expected==extra,(addr,expected,extra)
    if addr in (29888,31022):
        if addr==29888:
            assert i==466 and branch=='tight-cg-wide' and U==F('1.0976')
            r,left,right=map(F,['1.172','1.217','1.218'])
            assert [(z['add_chord_fees'][0][0],z['add_chord_fees'][-1][1]) for z in changes]==[(118223085,167003776),(117775048,174518916)]
        else:
            r,left,right=map(F,['1.177','1.230','1.231'])
            assert (extra[1][0],extra[-1][1])==(119362701,174637902)
        assert A<U<c and a<=r<m and U**2<2*r*r*(1-h)
        assert A<left and left**2<(r*r-U*U/4)*(5-sqhi)/2<(r*r-U*U/4)*(5-sqlo)/2<right**2
        assert sum(n for p,q,n in expected if p<=U*unit<q)==-160
        assert sum(n for p,q,n in expected if p<=left*unit<right*unit<=q)==640
        print('PENTAGON',addr,cat.RR[i],f,expected)
    for p,q,n in common+expected:events[p]+=f*n;events[q]-=f*n
    sums+=kk*f
    rows.append(dict(address=addr,listed_position=pos,parent=i,branch=branch,weight=f,
                     hypotheses=dict(zip(['a','b','A','c','k','m','g'],cat.RR[i]),danger=str(h)),
                     base=common,changes=changes))
    counts[branch]+=1
assert len(active)==len(rows)==425 and {29888,31022}<=active and sums==925890546976162116964
assert {x:v for x,v in events.items() if v}=={x:v for x,v in raw.items() if v}
print('ACTIVE BRANCHES',sorted(counts.items()))
result=dict(schema='0-based address, parent and listed position. Distances x=s*r in 1e-8 except thetaE3 in 1e-3 radians; k integer, danger exact rational. Triples [lo,hi,n] add n/320 on [lo,hi), times weight. Base order: three short, c,g,a-b,a-m. Changes are cumulative; angular replaces single chord, never both. J is per label; c+g combines two. See geometry appendix.',
            sum_kw=sums,branches=dict(counts),rows=rows)
Path(sys.argv[2]).write_bytes((json.dumps(result,sort_keys=True,separators=(',',':'))+chr(10)).encode('utf-8'))
print('R74_SA2_PASS')
