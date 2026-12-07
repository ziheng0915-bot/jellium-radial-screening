"""Exact Tammes gate; thresholds are from proven optimal 3D configurations.
Cohn (MIT DSpace hdl:1721.1/142661); external optimality via Musin--Tarasov and Robinson.
Defaults cover every narrower band by monotonicity.
"""
from fractions import Fraction as Q
import argparse,json,sys
ROWS={
12:([1,-8,-12,24,38,8,-12,-24,1],'.54','.55','.542636486829','.542636486831','1.0455'),
13:([-1,0,3,-2,4],'.56','.57','.563950300360','.563950300362','1.0708'),
23:([-1,-3,1,7],'.72','.73','.723078468333','.723078468335','1.343713')}
def check(k,x):
    co,l,h,lo,hi,_=ROWS[k];l,h,lo,hi=map(Q,(l,h,lo,hi))
    def ev(z):
        v=0
        for c in co[::-1]: v=c+z*v
        return v
    al=ah=Q(0)
    for i in range(len(co)-1,0,-1):
        v=[d*z for d in (al,ah) for z in (l,h)]
        al=min(v)+i*co[i]; ah=max(v)+i*co[i]
    if not(l<lo<hi<h and (al>0 or ah<0) and ev(lo)*ev(hi)<0):
        raise ValueError('algebraic root isolation')
    if not(1<x and x*x-x-1<=0):raise ValueError('shell ratio/golden corner')
    cap=1-1/(2*x*x)
    if not cap<lo:raise ValueError('shell threshold not strictly smaller than optimal cosine lower enclosure')
    return dict(max_neighbors=k,ratio=str(x),code_size=k+1,cosine_range=[str(lo),str(hi)],margin_at_least=str(lo-cap))
