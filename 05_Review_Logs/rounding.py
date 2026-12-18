from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import sys
sys.path.append(str(Path(__file__).resolve().parent.parent/'04_Exact_Python_Checks'))
import screen
core=screen.build()[0]
D=10**24
s=Q('.999824805135299337')
M=1000000006559249877727211
bill=s*(925890546976162116964+Q('181.9636')*169235694070419296)/(2*M)
a=Q(1447575668632805611751192689811,10**30)
b=a+Q(2,10**30)
k36=(core[0]*10**36//1,ceil(core[1]*10**36))
print("Kernel E36", *k36)
assert a<=Q(k36[0],10**36)<=core[0]<=core[1]<=Q(k36[1],10**36)<=b
lo=1448053927468053081215646
assert lo < (a+bill)*D <= (b+bill)*D < lo+1
excess=ceil(b*D)+bill*D-lo-1
assert excess==Q(253795754977845310055806,M)
log=Path(__file__).with_name("verify_all.py.log").read_text(encoding="utf8")
credits=[Q(x.split(" exact ")[1].split()[0]) for x in log.splitlines() if x.startswith(("R60 E24","outer E24","short E24"))]
assert len(credits)==3 and min(credits)>0
z=1448053927419448491963051
assert z<(a+bill-sum(credits))*D<=(b+bill-sum(credits))*D<z+1
assert ceil(Q(z+1,10**12))==1448053927420
assert 1448091799880-1448053927420==37872460
assert Q(".68")*s<Q(".68269")<Q(".68286")*s<Q(".683")*s
print("ROUNDING_AND_GATES_PASS",excess)
