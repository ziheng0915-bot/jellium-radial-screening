from fractions import Fraction as F
from geometry import corner,c12,c13
from functools import lru_cache
from pathlib import Path
import json,math
S={12:c12,13:c13,15:1-F(1,2)/F("1.0953")**2,16:1-F(1,2)/F("1.1233")**2}
def tests(l,m,h,d,K,L):
    x,y=S[K],S[L]
    return (0<d<l<m<h and corner([l,m],[l,m],l)<x and corner([l,m],[m,h],l)<x
            and corner([m,h],[m,h],l)<=y and corner([d,l],[l,m],l)<x and corner([d,l],[m,h],l)<x)
@lru_cache(None)
def certify(K):
    if K in (12,13):return
    from cap_bernstein import finite
    row=json.loads((Path(__file__).resolve().parents[1]/'data/cap_polynomials.json').read_text())[str(K)]
    c=list(map(F,row['coefficients']))
    assert c[0]==1 and min(c)>=0 and sum(c)<K+1 and F(row['cosine'])==S[K]
    a=[F(1)];b=[F(0),F(1)]
    p=[F(0)]*len(c)
    for j,w in enumerate(c):
        for i,z in enumerate(a):p[i]-=w*z
        aa=[F(0)]+[F(2*j+3,j+2)*z for z in b]
        for i,z in enumerate(a):aa[i]-=F(j+1,j+2)*z
        a,b=b,aa
    finite(p,F(-1),S[K])
