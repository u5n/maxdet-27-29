"""Stitch verified pages into a finite proof DAG in decreasing depth."""
from emit import *

def key(r,i):
    return f'{r}_{i}'

def prologue(imports):
    yield from (f'import {imp}'for imp in imports)
    yield ''
    yield 'namespace Upper29.Search'
    yield 'set_option maxHeartbeats 1200000'
    yield 'set_option maxRecDepth 8000'

def leaves(n):
    yield from prologue(['Upper29.Frames','Upper29.Route','Upper29.Terminal'])
    for j in range(n):
        yield f'theorem d29_{j} : Dead 29 n29_{j} := terminal stop{j}'
    yield 'end Upper29.Search'

def node(r,i,a,test=False):
    k=key(r,i)
    if test:
        yield f'example (hyp : ∀ g, Dead {r+1} g) : Dead {r} n{k} := by'
    else:
        yield f'theorem d{k} : Dead {r} n{k} := by'
    yield f'  refine Upper29.parent (es:=steps_{k}) (p:=page_{k}) ok_{k} ?_'
    es=a['es']
    if len(es)>10:
        subs=slices(es)
        tail='  '
        for j,s in enumerate(subs):
            nm=f'part{j}'
            yield f'  have {nm} : Closed {r} steps_{k}_{j} := by'
            for _,_,index in s:
                v='hyp _' if test else f'd{key(r+1,index)}'
                yield f'    refine Closed.cons ?_ ?_'
                yield f'    · exact {v}'
            yield '    exact Closed.nil _'
        q='part0'
        for j in range(1,len(subs)):q=f'(Closed.append {q} part{j})'
        yield '  exact '+q
    else:
        for _,_,j in es:
            v='hyp _' if test else f'd{key(r+1,j)}'
            yield f'  refine Closed.cons ?_ ?_'
            yield f'  · exact {v}'
        yield '  exact Closed.nil _'

def section(layer,parents,pages):
    yield from prologue([f'Upper29.{x}'for x in parents]+[f'Upper29.Steps.P{i:03d}' for i in pages])
    for r,i,a in layer:
        yield ''
        yield from node(r,i,a)
    yield ''
    yield 'end Upper29.Search'

def save(where,lines):
    txt='\n'.join(lines)+'\n'
    if not where.exists() or where.read_text()!=txt:where.write_text(txt)

def render_route(src,dest):
    data={r:load(src,r) for r in range(1,30)}
    save(dest/'Leaves.lean',leaves(len(data[29])))
    groups=list(chunks(data))
    loc={(r,i):j for j,records in enumerate(groups) for r,i,a in records}
    for k in range(4):
        layer=[(28,i,a)for i,a in enumerate(data[28])if i//174==k]
        pages=sorted(set(loc[r,i]for r,i,a in layer))
        save(dest/f'Tail{k}.lean',section(layer,['Leaves'],pages))
    front=[(r,i,a) for r in range(27,0,-1) for i,a in enumerate(data[r])]
    pages=sorted(set(loc[r,i]for r,i,a in front))
    save(dest/'Stem.lean',section(front,[f'Tail{k}'for k in range(4)],pages))

if __name__=='__main__':
    render_route(Path(sys.argv[1]),Path(sys.argv[2]))
