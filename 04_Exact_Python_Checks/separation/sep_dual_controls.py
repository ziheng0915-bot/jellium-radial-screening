"""Reject invalid dual witnesses by calls to the production proof."""
import json,tempfile,sys,copy
from pathlib import Path
from sep_dual import run
def test(path):
 d=json.loads(Path(path).read_text())
 cases=[('zero-smoothing',{'eps_sinc4':'0'},'bad spectral gap'),('unsupported-negative-atom',{'atoms':[['8','-1']]},'bad spectral gap'),('filled-zero-hole',{'atoms':[['0','1']]},'bad spectral gap'),('bad-dilation',{'lambda':'1.001'},'dilation does not repair'),('bad-attenuation',{'deficit_allowance':'0.001'},'dilation does not repair'),('negative-high-band',{'heights':[-5*v for v in d['heights']]},'proved negative high-band point'),('negative-real-inside',{'atoms':d['atoms']+[['4','1000000']]},'proved negative real-space point'),('discontinuous-end',{'heights':d['heights'][:-1]+[1]},'invalid compact spline')]
 with tempfile.TemporaryDirectory() as w:
  for name,updates,marker in cases:
   p=Path(w)/'mut.json';p.write_text(json.dumps(dict(d,**updates)))
   try:run(p,'all')
   except (ValueError,AssertionError) as e:
    if marker not in str(e):raise
   else:raise ValueError('accepted '+name)
   print('REJECT',name)
 print('EIGHT TARGETED MUTATIONS REJECTED')
if __name__=='__main__':test(sys.argv[1])
