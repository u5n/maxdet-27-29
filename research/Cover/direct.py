"""Reproduce the direct-recursion choice after proofs.py --head."""
from pathlib import Path
import hashlib,argparse
from build import HERE

def digest(t):return hashlib.sha256(t.encode()).hexdigest()

def apply(path,pre):
    t=path.read_text()
    if 'import Cover.DirectCorrect'in t:return digest(t)
    assert digest(t)==pre and t.startswith('import Cover.Census')
    lines=t.splitlines(keepends=True)
    lines[0]='import Cover.DirectCorrect\n'
    for i,line in enumerate(lines):
        if not line.startswith('theorem '):continue
        variant='header'if 'ready' in line else 'footer'
        lines[i]=line.replace('by decide +kernel',f'by apply Direct.{variant}; decide +kernel')
    out=''.join(lines)
    tmp=path.with_suffix('.new')
    tmp.write_text(out);tmp.replace(path)
    return digest(out)

def run(a):
    pool=a.dest/'Preflight'
    if a.plan:
        items=[]
        for f in sorted(pool.glob('V*.lean')):
            if (a.plan/'Preflight'/f.with_suffix('.olean').name).exists():continue
            pre=digest(f.read_text())
            items.append((f.stem,pre,apply(f,pre)))
        (a.dest/'direct.tsv').write_text(''.join('\t'.join(row)+'\n'for row in items))
        print('changed',len(items))
    else:
        for line in (HERE/'direct.tsv').read_text().splitlines():
            name,pre,post=line.split()
            assert apply(pool/(name+'.lean'),pre)==post
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    run(p.parse_args())
