"""Measure the actual addition in both State::singles bodies on the audit
example. This is diagnostic only. A changed implementation must fail loudly."""
from pathlib import Path
import os,subprocess,tempfile,shutil
here=Path(__file__).resolve().parent
root=here.parent
old='total+=2*price1(max(0LL,cutoff-D*(r-a[m-1]-b[m-1])),U);'
new='total+=lastTwo(lastBound,U);'
with tempfile.TemporaryDirectory(dir=root) as tmp:
    d=Path(tmp)
    for h in root.glob('*.h'):
        if h.name!='state.h':shutil.copyfile(h,d/h.name)
    (d/'probe.cpp').write_text(r"""
long long delta=-1;
#include "state.h"
int main(){
  K=2;cap=160;cutoff=1414213;C=F/4;
  need(cutoff*cutoff<=K*A*A && (cutoff+1)*(cutoff+1)>K*A*A);
  State x;
  x.bx={{468,469,4},{352,353,1}};
  need(!x.empty() && x.residual(5)==make_pair(0,0));
  // No positive-variance price or Gaussian table is needed on this box.
  need(x.singles());
  need(1288*1288<2*A && 1520*1520>2*A);
  cout<<delta;
}
""")
    env=dict(os.environ,TMPDIR=tmp)
    for name,header,line,want in [('v2',here/'v2-state.txt',old,0),
                                  ('v2.1',root/'state.h',new,10**9)]:
        s=header.read_text()
        if s.count(line)!=1:raise ValueError(name)
        s=s.replace(line,'{ I before=total; '+line+' delta=total-before; }')
        (d/'state.h').write_text(s)
        subprocess.run(['g++','-std=c++17','-O2','probe.cpp','-o','probe'],cwd=d,env=env,check=True)
        actual=int(subprocess.check_output(['./probe'],cwd=d,env=env))
        if actual!=want:raise ValueError((name,actual))
        print(name,'actual change in total',actual,'/ 1000000000, required 1 row')
