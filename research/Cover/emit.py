"""Emit the balanced radix-16 layer tables and the checked atlases."""
import argparse,sys
from pathlib import Path
from prefix import gen,emit,HERE
sys.set_int_max_str_digits(0)

def bitloc(r,i,j):
    x,y=r-1-i,r-1-j
    pos=y*y+x if x<y else x*x+x+y
    return 4*pos

def stamp(graph):
    r=len(graph)
    assert all(sum(abs(t)for i,t in v)<=7 for v in graph)
    return sum(t<<bitloc(r,i,j)for j,v in enumerate(graph)for i,t in v)

def integer(z):return str(z) if z>=0 else f'({z})'

def balanced(file,loader,if_leaf,chunk):
    counter=0
    def tree(rows):
        nonlocal counter
        if len(rows)==1:return if_leaf(rows[0])
        a,b=tree(rows[::2]),tree(rows[1::2])
        call=f'(.fork {a} {b})'
        if len(rows)<chunk:return call
        name=f'n{counter}'
        counter+=1
        print(f'noncomputable def {name} : Bank := {call}',file=file)
        return name
    return tree(loader)

def make_bank(src,dest,r):
    rows=emit.load(src,r)
    keys=[stamp(row['g'])for row in rows]
    assert len(set(keys))==len(keys)
    with (dest/f'Bank{r}.lean').open('w')as file:
        print('import Cover.Kernel\n\nnamespace Upper29.Cover\n',file=file)
        print(f'namespace Tree{r}',file=file)
        x=balanced(file,keys,lambda z:f'(.leaf {integer(z)})',64)
        print(f'noncomputable def root : Bank := {x}\nend Tree{r}\n',file=file)
        print(f'noncomputable def bank{r} : Layer := ⟨{len(keys)},Tree{r}.root⟩',file=file)
        print('\nend Upper29.Cover',file=file)
    print('bank',r,len(keys),'max bits',max(map(int.bit_length,keys)),flush=True)

def atlas(edges):
    if not edges:return '⟨1,0,0⟩'
    keys=[]
    routes=0
    for j,(v,perm,k)in enumerate(edges):
        assert k<2**20 and perm<2**156 and j<2**16
        keys.append(sum((t+8)<<(4*i) for i,t in v))
        routes|=(k+(perm<<20))<<(176*j)
    assert len(set(keys))==len(keys)
    p=max(1,len(keys))
    # Find an injective address for this small set. The Lean test does
    # not use injectivity of this address function as a hypothesis.
    while len({k%p for k in keys})<len(keys):
        p+=1 if p%2==0 else 2
    slots=sum(j<<(16*(k%p))for j,k in enumerate(keys))
    return f'⟨{p},{hex(slots)},{hex(routes)}⟩'

def intro(r,raw):
    yield f'import Cover.Bank{r}'
    yield f'import Cover.Bank{r+1}'
    if raw:yield f'import Cover.Frames{r}'
    yield ''
    yield 'namespace Upper29.Cover'
    yield 'set_option maxHeartbeats 50000000'
    yield 'set_option maxRecDepth 20000'

def page(r,i,a,raw=True,split=False):
    g=emit.index(r,i)
    p=f'page_{r}_{i}'
    k=f'atlas_{r}_{i}'
    yield ''
    if not raw:yield f'noncomputable def {g} : Raw := {emit.raw(a["g"])}'
    yield f'noncomputable def {p} : Page := {emit.page(a["page"])}'
    yield f'noncomputable def {k} : Atlas := {atlas(a["es"])}'
    check=f'valid bank{r} bank{r+1} {r} {i} {g} {p} {k}'
    if not split:
        yield emit.proof(f'ok_{r}_{i}',check)
        return
    yield emit.proof(f'mat_{r}_{i}',f'(suitable {g} {r} && (key {r} {g} == bank{r}.get {i}))')
    yield emit.proof(f'alg_{r}_{i}',f'{p}.algebra {g} {r} goal')
    yield emit.proof(f'run_{r}_{i}',f'links bank{r+1} {r} {g} {p} {k}')
    yield f'theorem ok_{r}_{i} : {check} = true := by'
    yield f'  rw [valid,mat_{r}_{i},alg_{r}_{i},run_{r}_{i}];rfl'

def make_steps(src,dest,r,raw,chunk,split,select=None):
    rows=emit.load(src,r)
    parts=[]
    cur=[]
    cost=0
    for i,a in enumerate(rows):
        if select is not None and i not in select:continue
        score=400+a['calls']+40*len(a['es'])+5*a['leaves']
        if cur and cost+score>chunk:
            parts.append(cur)
            cur=[]
            cost=0
        cur.append((i,a))
        cost+=score
    if cur:parts.append(cur)
    for j,part in enumerate(parts):
        lines=list(intro(r,raw))
        for i,a in part:lines.extend(page(r,i,a,raw,split))
        lines+=['','end Upper29.Cover','']
        (dest/'Steps'/f'D{r}_{j:04d}.lean').write_text('\n'.join(lines))
    print('depth',r,'nodes',len(rows),'parts',len(parts),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--banks',type=int,nargs='+')
    p.add_argument('--steps',type=int,nargs='+')
    p.add_argument('--inline',action='store_true')
    p.add_argument('--split',action='store_true')
    p.add_argument('--select',type=int,nargs='+')
    p.add_argument('--chunk',type=int,default=9000)
    a=p.parse_args()
    (a.dest/'Steps').mkdir(exist_ok=True,parents=True)
    for r in a.banks or []:make_bank(a.data,a.dest,r)
    for r in a.steps or []:make_steps(a.data,a.dest,r,not a.inline,a.chunk,a.split,a.select)
