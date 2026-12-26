"""Regenerate the 27-point layer for the orthogonal projection orientation.
Reuses the whole 26→27 address table, without assuming a comparison
of orientations. Both subsets are reconstructed as explicit Lean tables.
"""
import argparse,json,sys,re
from pathlib import Path
from tables import rows,table,digitcode
from prefix import HERE,gen,emit
from bridge import divide
from importlib.util import spec_from_file_location,module_from_spec
spec = spec_from_file_location("local_banks", HERE/'emit.py')
banks = module_from_spec(spec)
spec.loader.exec_module(banks)
sys.path.insert(0,str(HERE.parent/'Global29'))
from rankgen import mark

def trial(data,out):
    ids=list(map(int,(HERE/'fits26.txt').read_text().split()))
    names={}
    for p in sorted((HERE/'Tables').glob('T*.lean')):
        for i in re.findall(r'theorem ok_26_(\d+) : ',p.read_text()):
            names[int(i)]=p.stem
    take=set(ids)
    keys={}
    records=[]
    for q in rows(data):
        i=q['i']
        if i not in take: continue
        n=len(records)
        assert ids[n]==i
        a=table(q['keys'])
        count,g,b,d,w=a
        routes=[None]*count
        G=tuple(tuple(dict(u).get(j,0)for j in range(26)) for u in q['g'])
        for tag in q['keys']:
            z=digitcode(tag)
            slot=(z%b+(d>>(16*(z%g))&65535))%count
            assert routes[slot] is None and (w>>(104*slot))%(1<<104)==z
            v=tuple((z>>(4*(25-j))&15)-7 for j in range(26))
            M=tuple(u+(v[k],)for k,u in enumerate(G))+(v+(0,),)
            K,perm=gen.canon(M)
            idx=keys.setdefault(K,len(keys))
            assert perm<1<<135 and idx<1<<20
            routes[slot]=idx+(perm<<20)
        records.append(dict(j=n,i=i,t=names[i],routes=routes))
        if n%100==99:print(n+1,len(keys),flush=True)
    assert len(records)==len(ids)
    print('layers',len(records),'routes',sum(len(d['routes'])for d in records),
          'max',max(len(d['routes'])for d in records),'destinations',len(keys),flush=True)
    (out/'routes27.json').write_text(json.dumps(records,separators=(',',':')))
    keys=[dict(g=gen.target(M))for M in keys]
    (out/'s27.json').write_text(json.dumps(keys,separators=(',',':')))
    passed=[i for i,row in enumerate(keys)if mark(row['g'])is None]
    (out/'passed27.txt').write_text(''.join(f'{i}\n'for i in passed))
    print('pass',len(passed),'rejected',len(keys)-len(passed),flush=True)

def make_flow(records,out,chunk):
    (out/'Routes').mkdir(exist_ok=True,parents=True)
    (out/'Flows').mkdir(exist_ok=True,parents=True)
    blocks=[]
    cur=[];w=0
    def flush():
        nonlocal cur,w
        if not cur:return
        fname=f'R{len(blocks):04}'
        lines=['import Cover.Bank27','import Cover.DriveKernel']
        lines+=['import Cover.Tables.'+name for name in sorted({t for j,i,t,k,x in cur})]
        lines+=['','namespace Upper29.Cover.Sprint','set_option maxHeartbeats 50000000',
                'set_option maxRecDepth 20000','']
        for j,i,t,k,x in cur:
            r=sum(z<<(160*h)for h,z in enumerate(x))
            code=f'batch bank27 n26_{i} book_{i} {k} {len(x)} {hex(r)}'
            lines.append(emit.proof(f'accepted_{i}_{k}',code))
        lines+=['','end Upper29.Cover.Sprint','']
        (out/'Routes'/f'{fname}.lean').write_text('\n'.join(lines))
        blocks.append([(j,i,fname,k)for j,i,t,k,x in cur])
        print('R',len(blocks)-1,cur[0][0],len(cur),sum(len(t[4])for t in cur),flush=True)
        cur=[];w=0
    for row in records:
        j,i,t,x=[row[k]for k in ('j','i','t','routes')]
        for k in range(0,max(len(x),1),chunk):
            segment=x[k:k+chunk]
            if w+len(segment)+4>chunk:flush()
            cur.append((j,i,t,k,segment));w+=len(segment)+4
    flush()
    byrow=[[]for r in records]
    for block in blocks:
        for j,i,file,k in block:byrow[j].append((k,file))
    outputs=[]
    for first in range(0,len(records),72):
        segment=records[first:first+72]
        f=len(outputs)
        name=f'flow_{f:03}'
        imports=sorted({file for row in segment for k,file in byrow[row['j']]})
        lines=['import Global29.Fit26','import Cover.Drive']
        lines+=['import Cover.Routes.'+x for x in imports]
        lines+=['','namespace Upper29.Cover.Sprint','open Global29',
                'set_option maxHeartbeats 16000000','set_option maxRecDepth 20000','']
        parts=[]
        for row in segment:
            i,j=row['i'],row['j']
            mv=divide(byrow[j],lambda t:f'(batch_ok accepted_{i}_{t[0]})',
                  lambda k,x,y:f'(Moves.merge {x} {y})')
            leaf=f'(Flows.one (src:=fit26) (i:={j}) (ready ok_26_{i} (by decide +kernel)) {mv})'
            parts.append((j,leaf))
        proof=divide(parts,lambda z:z[1],lambda k,x,y:f'(Flows.merge {x} {y})')
        lines += [f'theorem {name} : Flows fit26 bank27 {first} {first+len(segment)} :=',
                  '  '+proof,'','end Upper29.Cover.Sprint','']
        (out/'Flows'/f'F{f:03}.lean').write_text('\n'.join(lines))
        outputs.append((first,name))
    proof=divide(outputs,lambda z:z[1],lambda k,x,y:f'(Flows.merge {x} {y})')
    lines=[f'import Cover.Flows.F{j:03}'for j in range(len(outputs))]
    lines+=['','namespace Upper29.Cover.Sprint','open Global29','',
            'theorem flows : Flows fit26 bank27 0 fit26.size :=','  '+proof,
            '','end Upper29.Cover.Sprint','']
    (out/'Axis.lean').write_text('\n'.join(lines))
    print('routes',len(blocks),'flows',len(outputs),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('src',type=Path)
    ap.add_argument('--dest',type=Path,default=HERE)
    ap.add_argument('--profiles',type=Path)
    ap.add_argument('--bank',action='store_true')
    ap.add_argument('--routes',type=int)
    a=ap.parse_args()
    a.src.mkdir(exist_ok=True,parents=True)
    if a.profiles:trial(a.profiles,a.src)
    if a.bank:banks.make_bank(a.src,a.dest,27)
    if a.routes:make_flow(json.loads((a.src/'routes27.json').read_text()),a.dest,a.routes)
