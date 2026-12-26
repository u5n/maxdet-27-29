"""Strict Solomon cut. Regenerate exact pages for the shallow prefix.
Terminal pages use only the explicit definitions of the paths they feed.
All branch and page assertions are checked as Lean propositions.
"""
import argparse
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'generators'/'upper'))
import gen
gen.CUTOFF = 320 * 7**12
gen.T = (2**28*gen.CUTOFF)**2
import emit

def enumerate_depth(depth, folder):
    from collections import Counter
    folder.mkdir(exist_ok=True, parents=True)
    matrices = [((0,),)]
    for r in range(1,depth):
        children={}
        counts=Counter()
        records=[]
        for j,M in enumerate(matrices):
            page,edges,calls,leaves=gen.solve(M)
            edges=[(v,ip,children.setdefault(g,len(children))) for v,ip,g in edges]
            records.append(dict(g=gen.target(M),page=page,es=edges,calls=calls,leaves=leaves))
            counts.update(calls=calls,leaves=leaves,edges=len(edges),probes=len(page[-1]))
        print(r,len(matrices),dict(counts),'children',len(children),flush=True)
        (folder/f's{r}.json').write_text(json.dumps(records,separators=(',',':')))
        matrices=list(children)
    (folder/f's{depth}.json').write_text(json.dumps([dict(g=gen.target(m))for m in matrices],separators=(',',':')))

def name(r): return f'Frames{r:02d}'
def frames(src,dest,r):
    rows=emit.load(src,r)
    lines=['import Upper29.Kernel','', 'namespace Upper29.Cover','']
    for i,a in enumerate(rows):
        lines.append(f'def {emit.index(r,i)} : Raw := {emit.raw(a["g"])}')
    lines+=['','end Upper29.Cover','']
    (dest/f'{name(r)}.lean').write_text('\n'.join(lines))

def shallow(src,dest,r):
    rows=emit.load(src,r)
    chunks=[]
    items=[]
    w=0
    for i,row in enumerate(rows):
        score = 350 + row['calls'] + 200*len(row['es'])
        if items and w+score>8500:
            chunks.append(items)
            items=[]
            w=0
        items.append((i,row))
        w+=score
    chunks.append(items)
    for j,chunk in enumerate(chunks):
        lines=[f'import Cover.{name(k)}' for k in [r,r+1]]
        lines+=['','namespace Upper29.Cover','set_option maxHeartbeats 50000000','set_option maxRecDepth 12000']
        for i,row in chunk:
            lines.append('')
            lines.extend(emit.data(r,i,row))
        lines+=['','end Upper29.Cover','']
        (dest/'Steps'/f'S{r:02d}_{j:03d}.lean').write_text('\n'.join(lines))
    print('depth',r,'nodes',len(rows),'parts',len(chunks))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path)
    p.add_argument('--generate',type=int)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--frames',type=int,nargs=2)
    p.add_argument('--shallow',type=int,nargs=2)
    args=p.parse_args()
    (args.dest/'Steps').mkdir(exist_ok=True,parents=True)
    if args.generate: enumerate_depth(args.generate,args.data)
    if args.frames:
        for n in range(args.frames[0],args.frames[1]+1):frames(args.data,args.dest,n)
    if args.shallow:
        for n in range(args.shallow[0],args.shallow[1]+1):shallow(args.data,args.dest,n)
