"""Record the smaller singleton trees in preorder in a fresh interpreter.
Use python3 -I -B review/singletons.py [path to HP-v2] for the old run."""
import sys, hashlib, json
from pathlib import Path
review=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve() if len(sys.argv)==2 else review.parent
pin=(review/'v2-PROOF.sha256').read_bytes()
if hashlib.sha256(pin).hexdigest()!='767b0b96d15d1ebf130970d608d6154ccf4e0407aabc6b62b0befc85b1d1869d':
    raise ValueError('v2 manifest')
for line in pin.decode().splitlines():
    h,name=line.split('  ',1)
    if name in ['singleton.py','tables.py'] or name.startswith('vendor/'):
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:
            raise ValueError(name)
sys.path[:0]=[str(root/'vendor'),str(root)]
import singleton
original=singleton.prices
def collect(vals,high,r):
    tag=original(vals,high,r)
    visit=sys._getframe(1).f_locals
    row=[visit['d'],visit['l'],r,sorted(vals.items()),sorted(high.items()),tag]
    print(json.dumps(row,separators=(',',':')))
    return tag
singleton.prices=collect
for k in (3,4):
    singleton.check(k)
