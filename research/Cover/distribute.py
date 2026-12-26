"""Isolate the initial long progression and permutation tests.
Run after widen.py. Preserve each proof line, including the equations
joining the pieces into the full first segment.
"""
from pathlib import Path
import re,hashlib
here=Path(__file__).resolve().parent/'Spread'
def store(f,lines):
    text='\n'.join(lines)+'\n'
    f.write_text(text)
    print(f.name,hashlib.sha256(text.encode()).hexdigest())
for i in (6255,6680):
    f=here/f'X{i}_00.lean'
    content=f.read_text().splitlines()
    idx=next(j for j,s in enumerate(content)if s.startswith('theorem gate'))
    header=content[:idx]
    use=[s for s in content[idx:-1] if s.startswith('theorem ')]
    tests=[s for s in use if 'theorem part'not in s]
    parts=[s for s in use if s not in tests]
    gate=[s for s in tests if 'theorem gate'in s]
    trials=[s for s in tests if s not in gate]
    assert len(gate)==len(parts)>0 and len(set(use))==len(use)
    names=[]
    batches=[gate]+[trials[a:a+2] for a in range(0,len(trials),2)]
    assert set(parts+sum(batches,[]))==set(use)
    for j,lines in enumerate(batches):
        name=f'Long{i}_{j:02}'
        names.append(name)
        store(here/(name+'.lean'),header+lines+['',content[-1]])
    store(f,['import Cover.Spread.'+n for n in names]+header+parts+['',content[-1]])
