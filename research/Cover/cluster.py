"""Group generated declarations into files to share Mathlib loading.

Run after deck.py and report.py.  For updates to the report only,
run report.py and then cluster.py --reports-only.  Grouping changes
the import graph, not the order of the equations or any reductions.
"""
from pathlib import Path
import argparse,re
from deck import HERE,save

# Retain early completed pages as self-contained modules.
SINGLES={0,1,2,9,11,15,16,17,81,82,83,84}
def dk(i):return f'D{i:03}'if i in SINGLES else f'G{i//4:03}'
def rp(i):return f'B{i//4:03}' if i>=4 else f'U{i//2:03}'
def group(path,folder,pfx,naming,relabel):
    boxes={}
    old=[]
    for i in range(85):
        x=path/folder/f'{pfx}{i:03}.lean'
        old.append(x)
        boxes.setdefault(naming(i),[]).append(x)
    for name,xs in boxes.items():
        y=path/folder/f'{name}.lean'
        if [y]==xs:continue
        imports={}
        body=[]
        for x in xs:
            lines=x.read_text().splitlines()
            end=0
            while lines[end].startswith('import '):
                imports[relabel(lines[end])]=None;end+=1
            body.extend(lines[end:])
        save(y,[*imports,*body,''])
    x=path/(folder+'.lean')
    lines=x.read_text().splitlines()
    end=0
    while lines[end].startswith('import '):end+=1
    top=['import Cover.Decks']if folder=='Reports'else[]
    top.extend(f'import Cover.{folder}.{name}'for name in boxes)
    save(x,[*top,*lines[end:],''])
    for x in old:
        if x.stem not in boxes:x.unlink()
    print(folder,len(boxes))

def rename(line):
    if line.startswith('import Cover.Decks.D'):return 'import Cover.Decks.'+dk(int(line[-3:]))
    return line

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--reports-only',action='store_true')
    a=p.parse_args()
    if not a.reports_only:
        group(a.dest,'Decks','D',dk,lambda x:x)
    group(a.dest,'Reports','Y',rp,rename)
