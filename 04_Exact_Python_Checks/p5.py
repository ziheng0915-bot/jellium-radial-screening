"""Finite arithmetic checks for Section 5. Tammes optimality is external."""
from fractions import Fraction as Q
from math import comb
import sys
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit('Use Python 3.10+ without -O')

def check_tammes():
    # Ascending coefficients from the optimal spherical codes table, n=3.
    bounds = {}
    for n,c,region,bracket in [
        (13,(1,-8,-12,24,38,8,-12,-24,1),('.54','.55'),('.542636486829','.542636486831')),
        (14,(-1,0,3,-2,4),('.56','.57'),('.563950300360','.563950300362'))]:
        l,r = map(Q,region)
        a,b = map(Q,bracket)
        assert l < a < b < r
        dl=dh=Q(0)
        for j in range(len(c)-1,0,-1):
            vals=[x*y+j*c[j] for x in (dl,dh) for y in (l,r)]
            dl,dh=min(vals),max(vals)
        def p(x):
            return sum(v*x**i for i,v in enumerate(c))
        assert (dl>0 or dh<0) and p(a)*p(b)<0
        bounds[n] = (a,b)
    return bounds

def _cert(f,l,h,depth=0):
    # Bernstein on a closed interval, no floating-point arithmetic.
    n=len(f)-1
    a=[sum(comb(k,i)*f[k]*l**(k-i)*(h-l)**i for k in range(i,n+1)) for i in range(n+1)]
    b=[sum(Q(comb(j,i),comb(n,i))*a[i] for i in range(j+1)) for j in range(n+1)]
    if min(b)>=0:
        return 1
    assert b[0]>=0 and b[-1]>=0 and depth<24
    m=(l+h)/2
    return _cert(f,l,m,depth+1)+_cert(f,m,h,depth+1)

def check_p5():
    tammes=check_tammes()
    a,b,m,d,H=map(Q,('1.09','1.192','1.141','.68','1.061'))
    D=b*b-a*a
    assert 0<D<d*d<a*a and b-m==m-a==Q('.051')
    w=(9998,27095,35340,31400,18693,5997,0,0,1324,1311,454,0,0,0,0,10)
    assert min(w)>=0
    f=[Q(0)]*len(w)
    for j,num in enumerate(w):
        # Rodrigues expansion of the normalized Legendre polynomial.
        for k in range((j+1)//2,j+1):
            f[2*k-j]+=Q(num*(-1)**(j-k)*comb(j,k)*comb(2*k,j),10000*2**j)
    diag=sum(f)
    c0=Q(w[0],10000)
    assert diag==Q('13.1622') and c0==Q('.9998')
    assert 27*c0-diag==Q('13.8324') and 182*c0==Q('181.9636')
    slope=sum(j*f[j]*Q(1,2)**(j-1) for j in range(1,len(f)))
    assert slope>0
    minus=[-v for v in f]
    far=_cert(minus,Q(-1),Q(1,2))
    upper=minus.copy()
    upper[0]+=Q(27,4)-slope/2
    upper[1]+=slope-27
    upper[2]+=27
    near=_cert(upper,1-b*b/(2*a*a),1-a*a/(2*b*b))
    assert Q('1.733')**2>3 and 27*(6*b+Q('1.733')*(b-a))**2<65*(4*a*a)**2
    # Common-neighbor counts for each short axis.
    assert Q('.943')**2 < 3*a*a/4
    for lo,n,R in [(d,13,Q('1.143')),(Q(1),11,Q('1.083'))]:
        assert R*R > b*b-lo*lo/4
        t=Q(22,7*n)
        assert t<1
        sn=t-t**3/6+t**5/120
        assert (D/lo)**2+(R-Q('.943'))**2+4*R*R*sn*sn < d*d
    # Near-axis coupling excludes six mutually H-separated neighbors.
    L=Q('.912')
    assert L*L<a*a-b*b/4 and H*H>b*b-a*a/4
    assert (2*L-H)*a/(2*H)>D/a
    starts=tuple(map(Q,('.68','.93','1','1.04','1.061')))
    fees=tuple(map(Q,('77','38','25','18','8.4')))
    caps=tuple(map(Q,('5.48','2.14','1.40','1.02','.84')))
    assert starts[0]==d and starts[-1]==H<a
    short=[]
    for r,fee,cap in zip(starts,fees,caps,strict=True):
        g=minus.copy()
        g[0]+=cap
        short.append(_cert(g,Q(1,2),1-r*r/(2*b*b)))
        count=12 if r<1 else 10
        extra=comb(count,2)*65*(b-m)**2 if r<H else 0
        assert count*cap+extra<=fee
    return dict(tammes=tammes, far=far, near=near, short=tuple(short), slope=slope,
                cuts=starts[1:]+(a,b), fees=fees, constant=182*c0)

if __name__=='__main__':
    print(check_p5())
    print('P5_ANGULAR_PASS')
