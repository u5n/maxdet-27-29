"""Activate the shortcut both for the partitioned pages and for a few
additional ordinary checks. Run after partition.py, rapid.py and swift.py.
"""
import hashlib,argparse,re
from pathlib import Path
from build import HERE
import rapid

def digest(t):return hashlib.sha256(t.encode()).hexdigest()
def apply(path,pre):
    t=path.read_text()
    if 'import Cover.Swift' in t:return digest(t)
    assert digest(t)==pre
    if t.startswith('import Cover.Front'):
        out=rapid.transform(t).replace('import Cover.RapidCorrect','import Cover.SwiftCorrect').replace('Rapid.ready','Swift.ready')
    else:
        assert t.startswith('import Cover.Partition')
        out=t.replace('import Cover.Partition','import Cover.SwiftPart')
        out,hits=re.subn(r'(theorem s\d+_p\d+ : .*? = true := )by decide \+kernel',r'\1by apply Swift.partial_ok; decide +kernel',out)
        assert hits
    tmp=path.with_suffix('.new')
    tmp.write_text(out);tmp.replace(path)
    return digest(out)

def run(a):
    pool=a.dest/'Sheets'
    if a.plan:
        items=[]
        direct={s.split()[0]for s in (HERE/'swift.tsv').read_text().splitlines()}
        for f in sorted(pool.glob('H*.lean')):
            if f.stem in direct or f.stem in a.omit or (a.plan/'Sheets'/f.with_suffix('.olean').name).exists():continue
            pre=digest(f.read_text())
            items.append((f.stem,pre,apply(f,pre)))
        (a.dest/'fragment.tsv').write_text(''.join('\t'.join(row)+'\n'for row in items))
        print('changed',len(items))
    else:
        for line in (HERE/'fragment.tsv').read_text().splitlines():
            name,pre,post=line.split()
            assert apply(pool/(name+'.lean'),pre)==post
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path)
    p.add_argument('--omit',nargs='*',default=[])
    p.add_argument('--dest',type=Path,default=HERE)
    run(p.parse_args())
