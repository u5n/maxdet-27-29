"""Extract the precise local import closure of key proof modules.
Only import dependencies are counted, not individual proof-term edges.
The hashes come from the source plan verified by check_logs.py.
"""
from pathlib import Path
from collections import Counter
import argparse,hashlib
from second import graph

HERE=Path(__file__).resolve().parent
PLAN=HERE.parent/'logs'/'round2'/'audit'/'all-modules.log'
KEYS=('Cover.Conclusion','Cover.Ascent','Cover.Reports','Cover.PoolCheck',
      'Global27.Checkpoint','Global27.Layout08','Global27.Span')
def closure(g,name):
    found=set()
    def walk(m):
        if m in found:return
        found.add(m)
        for n in g[m]:walk(n)
    walk(name)
    return [r for r in g if r in found]

def report(plan,name):
    g=graph(plan)
    if name:
        for m in closure(g,name):print(m)
        return
    print('source plan SHA256',hashlib.sha256(plan.read_bytes()).hexdigest())
    print('local modules',len(g))
    for root in KEYS:
        ms=closure(g,root)
        selected=set(ms)
        done=set()
        for m in ms:
            assert set(g[m]).issubset(done)
            done.add(m)
        assert done==selected
        counts=Counter(m.split('.')[0] for m in ms)
        print(root,'imports (including itself)',len(ms))
        print('  '+' '.join(k+'='+str(v) for k,v in sorted(counts.items())))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path,default=PLAN)
    p.add_argument('--module',help='print the module names in dependency order')
    args=p.parse_args()
    report(args.plan,args.module)
