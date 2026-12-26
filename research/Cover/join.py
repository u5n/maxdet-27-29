"""Link checked local pages into global sharp-cut coverage statements."""
import re, argparse
from pathlib import Path
from prefix import HERE, emit
import route

def write(dest,name,imports,lines):
    out=['import Cover.'+x for x in imports]
    out+=['','namespace Upper29.Cover','set_option maxHeartbeats 5000000',
            'set_option maxRecDepth 12000','']+lines+['','end Upper29.Cover','']
    (dest/f'{name}.lean').write_text('\n'.join(out))

def shallow(src,dest):
    steps=['Steps.'+x.stem for x in sorted((dest/'Steps').glob('S*.lean'))]
    lines=[]
    for i in range(len(emit.load(src,22))):
        lines.append(f'theorem d22_{i} : Success 22 n22_{i} := '
          f'finish22 (i:={i}) (by decide) (by decide +kernel)')
    for r in range(21,0,-1):
        for i,a in enumerate(emit.load(src,r)):
            lines+=['']
            for row in route.node(r,i,a):
                row=row.replace(' Upper29.parent ', ' continue_at (by decide) ')
                lines.append(row.replace('Dead','Success').replace('Closed','Children'))
    lines+=['','theorem coverage22 : Covers 22 bank22 := init22 d1_0']
    write(dest,'Lift22',['Prefix']+steps,lines)

def proof(terms):
    if len(terms)==1:return terms[0]
    mid=len(terms)//2
    return f'(Segment.merge {proof(terms[:mid])} {proof(terms[mid:])})'

def lift(dest,r,chunk):
    files=sorted((dest/'Steps').glob(f'D{r}_*.lean'))
    blocks=[]
    ids=[]
    steps=[]
    last=-1
    for i,file in enumerate(files):
        entries=list(map(int,re.findall(fr'theorem ok_{r}_(\d+) :',file.read_text())))
        assert entries and entries[0]==last+1 and entries==list(range(entries[0],entries[-1]+1))
        last=entries[-1]
        ids+=entries
        steps+=['Steps.'+file.stem]
        if len(ids)>=chunk or i==len(files)-1:
            block=f'Segment{r}_{len(blocks):02d}'
            fn=f'part{r}_{len(blocks)}'
            cells=[f'(Segment.one (step ok_{r}_{i}))'for i in ids]
            write(dest,block,['Walk']+steps,[
                f'theorem {fn} : Segment bank{r} bank{r+1} {r} {ids[0]} {len(ids)} :=',
                '  '+proof(cells)])
            blocks.append((block,fn))
            ids=[]
            steps=[]
    write(dest,f'Lift{r+1}',[f'Lift{r}']+[x[0]for x in blocks],[
        f'theorem walk{r} : Segment bank{r} bank{r+1} {r} 0 bank{r}.size :=',
        '  '+proof([x[1]for x in blocks]),'',
        f'theorem coverage{r+1} : Covers {r+1} bank{r+1} := advance coverage{r} walk{r}'])

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--chunk',type=int,default=250)
    a=p.parse_args()
    shallow(a.data,a.dest)
    for n in range(22,26):lift(a.dest,n,a.chunk)
