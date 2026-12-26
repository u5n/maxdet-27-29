"""Apply the direct recursors to the selected terminal modules.
Run after tailgen.py and subdivide.py.
"""
from pathlib import Path
import re,hashlib,argparse
from build import HERE

def digest(t):return hashlib.sha256(t.encode()).hexdigest()

def apply(path,pre):
    t=path.read_text()
    if 'import Cover.CruiseCorrect' in t:return digest(t)
    assert digest(t)==pre
    lines=t.splitlines(keepends=True)
    assert lines[0].strip()in ('import Cover.Subtask','import Cover.Subdivide')
    lines[0]='import Cover.CruiseCorrect\n'
    hits=0
    for j,x in enumerate(lines):
        if not x.startswith('theorem ') or 'by decide +kernel' not in x: continue
        key=x.split()[1]
        method=next((w for k,w in [('gate','Gate'),('part','Segment'),('last','Suffix'),
                     ('trial','Trial'),('rest','Rest'),('pass','Whole')]if key.startswith(k)),None)
        if method is None: assert key.startswith('good'); continue
        lines[j]=x.replace('by decide +kernel',f'by apply Cruise.checked{method}; decide +kernel')
        hits+=1
    assert hits
    out=''.join(lines)
    tmp=path.with_suffix('.new')
    tmp.write_text(out);tmp.replace(path)
    return digest(out)

def run(a):
    pool=a.dest/'Tails'
    if a.plan:
        items=[]
        for f in sorted(pool.glob('T*.lean')):
            if (a.plan/'Tails'/f.with_suffix('.olean').name).exists()or f.stem in a.omit:continue
            pre=digest(f.read_text())
            items.append((f.stem,pre,apply(f,pre)))
        (a.dest/'cruise.tsv').write_text(''.join('\t'.join(row)+'\n'for row in items))
        print('changed',len(items))
    else:
        for line in (HERE/'cruise.tsv').read_text().splitlines():
            name,pre,post=line.split()
            assert apply(pool/(name+'.lean'),pre)==post
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path)
    p.add_argument('--omit',nargs='*',default=[])
    p.add_argument('--dest',type=Path,default=HERE)
    run(p.parse_args())
