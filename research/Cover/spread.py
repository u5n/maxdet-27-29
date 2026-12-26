"""Spread a single long terminal proof over independent kernel processes.

Run immediately after cruise.py. Each original declaration is preserved
as text, with a changed import graph and file-level options repeated.
"""
from pathlib import Path
import re,hashlib,argparse
HERE=Path(__file__).resolve().parent
def digest(b):return hashlib.sha256(b).hexdigest()

def run(base,key,count):
    tag=f'T{key:04}'
    original=base/'Tails'/(tag+'.lean')
    verify={t[0]:t[2]for line in (base/'cruise.tsv').read_text().splitlines() if(t:=line.split())}
    assert digest(original.read_bytes())==verify[tag]
    lines=original.read_text().splitlines()
    start=next(i for i,s in enumerate(lines)if s.startswith('def core'))
    pivot=next(i for i,s in enumerate(lines)if s.startswith('theorem gate')or s.startswith('theorem part'))
    last=next(i for i,s in enumerate(lines)if s.startswith('theorem last'))
    options=lines[2:start]
    trailer=lines[-1]
    assert trailer.startswith('end ')
    sub=base/'Spread'
    sub.mkdir(exist_ok=True)
    out=[]
    def save(f,part):
        data='\n'.join(part+[trailer,'']).encode()
        if not f.exists()or f.read_bytes()!=data:f.write_bytes(data)
        print(f.relative_to(base),digest(data))
        out.extend(s for s in part if s.startswith(('def ','theorem ')))
    root='Root'+str(key)
    save(sub/(root+'.lean'),lines[:pivot])
    idx=[]
    for i in range(pivot,last):
        m=re.search(f'^theorem part{key}_([0-9]+) ',lines[i])
        if m:
            assert len(idx)==int(m[1])
            idx.append(i+1)
    assert idx and all(not s for s in lines[idx[-1]:last])
    previous=pivot
    names=[]
    for j in range(0,len(idx),count):
        name=f'X{key}_{j//count:02}'
        names.append(name)
        hi=idx[min(len(idx),j+count)-1]
        save(sub/(name+'.lean'),['import Cover.Spread.'+root]+options+lines[previous:hi]+[''])
        previous=hi
    tail=['import Cover.Spread.'+s for s in names]+options+lines[last:-1]
    assert out+[s for s in tail if s.startswith(('def ','theorem '))]==[s for s in lines if s.startswith(('def ','theorem '))]
    save(original,tail)
    print('segments',len(idx),'groups',len(names),'declarations preserved',len(out))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=HERE)
    p.add_argument('--key',type=int,default=6680)
    p.add_argument('--count',type=int,default=5)
    a=p.parse_args()
    run(a.root,a.key,a.count)
