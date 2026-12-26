"""Compare the direct walk over Lean declarations with the local import plan."""
from pathlib import Path
from collections import Counter
import re
from second import graph
from subgraphs import closure
ROOT=Path(__file__).resolve().parent.parent
LOG=ROOT/'logs'/'round2'/'audit'

def main():
    if not __debug__:raise RuntimeError('assertions required')
    text=(LOG/'uncached29.log').read_text()
    assert text.count('exit=0')==1
    assert re.findall(r'^root (.+)$',text,re.M)==['Upper29.Cover.Ends.Fast.optimal']
    assert set(re.findall(r'^reachable axiom (.+)$',text,re.M))=={'propext','Classical.choice','Quot.sound'}
    assert set(re.findall(r'^no reference to (.+)$',text,re.M))=={f'Order{n}.optimal_if_empty' for n in (27,29)}
    assert set(re.findall(r'^proof uses (.+)$',text,re.M))=={'Exact.attained29','Upper29.Cover.Ends.passed',
         'Upper29.Cover.Ends.Fast.remaining','Upper29.Cover.Ends.pool_cleared'}
    head=re.findall(r'^declarations (\d+) direct edges (\d+) source modules (\d+)$',text,re.M)
    assert len(head)==1
    n,e,m=map(int,head[0])
    rows={k:int(t) for k,t in re.findall(r'^module (.+) declarations (\d+)$',text,re.M)}
    assert len(rows)==m and sum(rows.values())==n and min(rows.values())>0
    allmods=graph(LOG/'all-modules.log')
    imported=set(closure(allmods,'Cover.Conclusion'))
    local=allmods.keys()&rows.keys()
    assert local<=imported and 'Cover.Conclusion'in local
    print('kernel declaration walk',n,'declarations',e,'references',m,'modules')
    print('local modules imported',len(imported),'reached',len(local),'unreached',len(imported-local))
    print('local declarations',sum(rows[k]for k in local),'external',sum(v for k,v in rows.items()if k not in local))
    print('external modules',m-len(local))
    print('local modules reached by family')
    for k,v in sorted(Counter(m.split('.')[0]for m in local).items()): print(k,v)
    print('three standard axioms only')
if __name__=='__main__':main()
