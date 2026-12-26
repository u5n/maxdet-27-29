"""Match every square terminal by an explicit rank witness or exact permutation.
The diagnostics are independent of the proof in Lean.
"""
import argparse,gzip,json,collections,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'Odd'),str(HERE.parents[1]/'Global29')]
import verify,rankgen
if not __debug__:raise RuntimeError('assertions required')
def pack(v):return sum(j<<(5*i)for i,j in enumerate(v))
def unpack(z):return [(z>>(5*i))&31 for i in range(29)]
def values(z):return tuple((z>>(4*i)&15)-7 for i in reversed(range(27)))
def view(t):
    return tuple(tuple((x-28*(i==j)-1)//4 for j,x in enumerate(a))for i,a in enumerate(t))
def colors(g):
    ns=[[(j,t)for j,t in enumerate(r)if t]for r in g]
    sizes=collections.Counter(g)
    c=[sizes[r] for r in g]
    for _ in range(30):
        s=[(c[i],tuple(sorted((c[j],t)for j,t in row)))for i,row in enumerate(ns)]
        q={a:j for j,a in enumerate(sorted(set(s)))}
        v=list(map(q.get,s))
        if v==c:return tuple(sorted(collections.Counter(s).items())),v
        c=v
    raise RuntimeError('color refinement')
def iso(g,h,c,d):
    # Backtrack only along unresolved color ties. Repeated identical
    # columns in one color class can always be mapped greedily.
    options=[tuple(j for j,w in enumerate(d)if v==w) for v in c]
    p=[None]*29
    def visit(fixed,todo,free):
        if not todo:return p
        i=min(todo,key=lambda j:(len(options[j]),-sum(g[j][x]!=0 for x in fixed)))
        seen=set()
        for j in options[i]:
            if j not in free or h[j] in seen:continue
            seen.add(h[j])
            if not all(g[i][a]==h[j][p[a]] for a in fixed):continue
            p[i]=j
            if visit(fixed+[i],todo-{i},free-{j}):return p
        return None
    return visit([],set(range(29)),set(range(29)))
def run(a):
    t=time.monotonic()
    ref=collections.defaultdict(list)
    for pos,(mode,i,k,base,j) in enumerate(verify.records()):
        g=view(base)
        key,c=colors(g)
        ref[key].append((pos,mode,i,k,g,c))
    print('index',sum(map(len,ref.values())),'classes',len(ref),'maximum',max(map(len,ref.values())),flush=True)
    stats=collections.Counter()
    tags=collections.Counter()
    Z=json.loads((a.src/'s27.json').read_text())
    ids=list(map(int,(a.src/'passed27.txt').read_text().split()))
    prev=None
    with a.output.open('w')as out:
        for s,line in enumerate(a.term.open()):
            i,u,l,t0,y,k=map(int,line.split())
            if i!=prev:
                prev=i
                _,_,profiles,_=json.loads(gzip.decompress((a.db/f'g{i:04}.gz').read_bytes()))
                cols=Z[ids[i]]['g']
                old=tuple(tuple(dict(a0).get(j,0)for j in range(27))for a0 in cols)
            x,b=values(profiles[u][1]),values(y)
            M=tuple(old[j]+(x[j],b[j]) for j in range(27))+(x+(0,t0),b+(t0,0))
            D=[[(j,w)for j,w in enumerate(z)if w]for z in M]
            mark=rankgen.mark(D)
            if mark is not None:
                stats['rank']+=1
                print('R',mark,file=out)
            else:
                key,c=colors(M)
                for pos,mode,p,k1,g,dc in ref[key]:
                    if k1 and k!=k1:continue
                    perm=iso(g,M,dc,c)
                    if perm is None:continue
                    assert sorted(perm)==list(range(29))
                    assert all(g[a0][b0]==M[perm[a0]][perm[b0]] for a0 in range(29)for b0 in range(29))
                    tags[p]+=1;stats[mode]+=1
                    print('L',pos,p,hex(pack(perm)),file=out)
                    break
                else:
                    stats['miss']+=1
                    print('U',i,u,l,t0,y,k,file=out)
                    if stats['miss']<=10:print('UNRESOLVED',s,i,u,l,t0,k,len(ref[key]),flush=True)
            if s%5000==4999:
                print('records',s+1,dict(stats),'used',len(tags),'time',round(time.monotonic()-t,2),flush=True)
                out.flush()
    print('total',s+1,dict(stats),'used',len(tags),'time',round(time.monotonic()-t,2),flush=True)
    assert not stats['miss']

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('src','db','term','output'):p.add_argument(name,type=Path)
    run(p.parse_args())
