"""Record or replay the direct-recursion checker on individual sheets.
Generate the sheet files and run rapid.py first.
"""
import hashlib,argparse,re
from pathlib import Path
from build import HERE

def digest(src):return hashlib.sha256(src.encode()).hexdigest()

def apply(file,pre):
    t=file.read_text()
    if 'import Cover.SwiftCorrect' in t:return digest(t)
    assert digest(t)==pre and t.startswith('import Cover.RapidCorrect')
    out=t.replace('import Cover.RapidCorrect','import Cover.SwiftCorrect').replace('Rapid.ready','Swift.ready')
    assert 'Swift.ready' in out
    tmp=file.with_suffix('.new')
    tmp.write_text(out);tmp.replace(file)
    return digest(out)

def run(a):
    pool=a.dest/'Sheets'
    if a.plan:
        locked=set()
        for f in (HERE.parent/'logs'/'round2').glob('*.log'):
            if not f.name.startswith(('continuation','rapid','retry')):continue
            locked.update(re.findall(r'build Cover\.Sheets\.(H\d+) ',f.read_text(errors='ignore')))
        items=[]
        for line in (HERE/'rapid.tsv').read_text().splitlines():
            name,pre=line.split()
            if name in locked or (a.plan/'Sheets'/(name+'.olean')).exists():continue
            items.append((name,pre,apply(pool/(name+'.lean'),pre)))
        (a.dest/'swift.tsv').write_text(''.join('\t'.join(row)+'\n'for row in items))
        print('changed',len(items))
    else:
        for line in (HERE/'swift.tsv').read_text().splitlines():
            name,pre,post=line.split()
            assert apply(pool/(name+'.lean'),pre)==post
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    run(p.parse_args())
