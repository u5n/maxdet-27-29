"""Render the exact search to small kernel-checked modules."""
import json
import sys
from pathlib import Path
from gen import T

def load(src,r):
    return json.loads((src/f's{r}.json').read_text())

def tup(v): return '⟨'+','.join(map(str,v))+'⟩'
def ls(v): return '['+','.join(map(str,v))+']'
def raw(g): return tup([ls(ls(map(tuple,col)) for col in g)])
def index(r,i): return f'n{r}_{i}'

def page(p):
    d,w,z,lines,prs=p
    return tup([d,w,z,ls(tup([u,s,l,c,str(b).lower()])for u,s,l,c,b in lines),ls(map(tup,prs))])

def edges(es,r):
    return ls(tup([ls(map(tuple,v)),ip,index(r+1,i)])for v,ip,i in es)

def proof(name,typ):
    return f'theorem {name} : {typ} = true := by decide +kernel'

def slices(es,w=10):
    return [es[h:h+w]for h in range(0,len(es),w)]

def data(r,i,a):
    key=f'_{r}_{i}'
    e='steps'+key
    p='page'+key
    g=index(r,i)
    es=a['es']
    yield f'def {p} : Page := {page(a["page"])}'
    if len(es)<=10:
        yield f'def {e} : List Edge := {edges(es,r)}'
        yield proof('ok'+key,f'{p}.checked {e} {g} {r} {T}')
        return
    parts=slices(es)
    allnames=[]
    for j,part in enumerate(parts):
        ej=f'{e}_{j}'
        allnames.append(ej)
        yield f'def {ej} : List Edge := {edges(part,r)}'
        yield proof(ej+'_ok',f'{ej}.all (fun e => e.ok {g} {r})')
    yield f'def {e} : List Edge := ' + ' ++ '.join(allnames)
    yield proof(p+'_algebra',f'{p}.algebra {g} {r} {T}')
    yield proof(p+'_cover',f'{p}.cover {e} {r}')
    yield f'theorem ok{key} : {p}.checked {e} {g} {r} {T} = true := by'
    yield '  rw [Page.checked, Bool.and_eq_true, Bool.and_eq_true]'
    yield f'  refine ⟨⟨{p}_algebra, ?_⟩, {p}_cover⟩'
    yield f'  simp only [{e}, List.all_append, '+', '.join(t+'_ok' for t in allnames)+', Bool.and_self]'

def chunks(all):
    s=0
    acc=[]
    for r in range(28,0,-1):
        for i,a in enumerate(all[r]):
            score=350+a['calls']+150*len(a['es'])
            if acc and s+score>10800:
                yield acc
                acc=[]
                s=0
            acc.append((r,i,a))
            s+=score
    if acc:yield acc

def render(src,dest):
    dest.mkdir(exist_ok=True,parents=True)
    (dest/'Steps').mkdir(exist_ok=True)
    all={r:load(src,r)for r in range(1,30)}
    with (dest/'Frames.lean').open('w') as f:
        print('import Upper29.Kernel\n\nnamespace Upper29.Search\n',file=f)
        for r,records in all.items():
            for i,a in enumerate(records):
                print(f'def {index(r,i)} : Raw := {raw(a["g"])}',file=f)
        print('\nend Upper29.Search',file=f)
    for shard,records in enumerate(chunks(all)):
        with (dest/'Steps'/f'P{shard:03d}.lean').open('w') as f:
            print('import Upper29.Frames\n\nnamespace Upper29.Search\nset_option maxHeartbeats 50000000\nset_option maxRecDepth 12000',file=f)
            for r,i,a in records:
                print('',file=f)
                for line in data(r,i,a):print(line,file=f)
            print('\nend Upper29.Search',file=f)
        print(shard,len(records),sum(a['calls'] for _,_,a in records),sum(len(a['es']) for _,_,a in records))

if __name__=='__main__':
    render(Path(sys.argv[1]), Path(sys.argv[2]))
