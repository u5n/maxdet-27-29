"""Verify the specific extra re-elaboration and replay records from round two.

This script does not invoke Lean. The recorded .olean hashes, the final
source graph, the per-file extra replay logs and the selected build log
are cross-checked. A partially replayed batch receives credit only for
individual successful returns, never for the last pending invocation.
"""
from pathlib import Path
from collections import Counter
import re,sys
import build_evidence as e
from second import graph,check
from rebuild_keys import KEYS

HERE=Path(__file__).resolve().parent
LOG=HERE.parent/'logs'/'round2'/'audit'
SHA='[0-9a-f]{64}'
def main():
    if not __debug__:raise RuntimeError('assertions required')
    plan=LOG/'all-modules.log'
    parents=graph(plan)
    obj=e.objects(LOG/'objects.log')
    assert parents.keys()==obj.keys()
    total=set()
    for group in sorted((HERE/'replay-groups').glob('*.txt')):
        raw=(LOG/('replay-'+group.stem+'.log')).read_text()
        expected=check.order(parents,group.read_text().split(),False)
        begin=re.findall(r'^\S+ replay (\d+)/(\d+) ([\w.]+) source_SHA256=('+SHA+')$',raw,re.M)
        passed=re.findall(r'^passed ([\w.]+)\nKernel replay passed 1$',raw,re.M)
        for i,(n,N,m,h) in enumerate(begin):
            assert int(n)==i+1 and int(N)==len(expected)
            assert m==expected[i]and obj[m][0]==h
        assert passed==expected[:len(passed)]
        assert len(passed)<=len(begin)<=len(passed)+1
        if len(passed)==len(expected):
            assert f'replay passed {len(passed)}\n' in raw and 'completed wall='in raw
        assert 'Traceback'not in raw
        print('extra kernel replay',group.stem,'passed',len(passed),'of',len(expected))
        total.update(passed)
    print('distinct additional kernel replays with matching source hashes',len(total))
    for name,n in sorted(Counter(m.split('.')[0]for m in total).items()):print('replayed',name,n)
    if '--progress'not in sys.argv:
        index=(LOG/'replays.log').read_text()
        rec={m:h for m,h in re.findall(r'^indexed ([\w.]+) ('+SHA+') ',index,re.M)}
        new={m for m in rec if m.split('.')[0]in ('Global27','Global29','Cover')}
        assert new==total and len(rec)-len(total)==654
        assert all(obj[m][0]==h for m,h in rec.items())
        print('indexed from both rounds',len(rec),'of',len(obj))
    assert 'Cover.Conclusion'in total
    log=(LOG/'rebuild.log').read_text()
    start=re.findall(r'^\S+ repeat (\d+) of (\d+) ([\w.]+) source_SHA256=('+SHA+')$',log,re.M)
    finish=re.findall(r'^\S+ exit 0 ([\w.]+) output_SHA256=('+SHA+') elapsed ',log,re.M)
    order=[m for m in parents if m in KEYS]
    for i,(j,N,m,h) in enumerate(start):
        assert int(j)==i+1 and int(N)==len(KEYS) and order[i]==m and obj[m][0]==h
    for i,(m,h) in enumerate(finish):
        assert order[i]==m and obj[m][1]==h and 'byte-identical '+m+'\n'in log
    print('extra elaborations matched',len(finish),'of',len(KEYS))
    if '--progress'not in sys.argv:
        assert len(start)==len(finish)==len(KEYS)
        assert f'matched {len(KEYS)} new outputs to the recorded SHA-256 digests'in log
        assert set(KEYS)<=total
        print('all selected extra elaborations also have a matching extra kernel replay')
if __name__=='__main__':main()
