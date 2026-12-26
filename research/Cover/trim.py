"""Optional filters on the registered 28-point words.

The resulting map is checked on the entire old register. All counts
printed here are external diagnostics until the corresponding Lean
proofs have been compiled.
"""
from terminal import *
import gzip
import jacobigen,branchgen,deck
if not __debug__:raise RuntimeError('assertions required')

def unpack(db,i):
    return json.loads(gzip.decompress((db/f'g{i:04}.gz').read_bytes()))

def matrix(g):return tuple(tuple(dict(c).get(j,0)for j in range(27))for c in g)

def pack(xs,width):
    return sum(t<<(width*i)for i,t in enumerate(xs))

def condense(g,D,old,limit):
    b=branchgen.branch(g,limit)
    T=D*gen.T
    ceiling=math.isqrt(T)
    kept=[]
    code=[]
    bad={}
    branch_count=0
    for i,(e,x)in enumerate(old):
        if e<=ceiling and e*ceiling<=T:
            code.append(65535)
            continue
        m=jacobigen.witness(D,e)
        if m:
            assert m<2**144 and jacobigen.drop(D,e,m)
            code.append(~bad.setdefault(m,len(bad)))
            continue
        if not branchgen.allow(b,x):
            branch_count+=1
            code.append(65534)
            continue
        ceiling=max(ceiling,e)
        code.append(len(kept))
        kept.append(i)
    if not branch_count:b=branchgen.ZERO
    n=len(kept)
    assert n+len(bad)<65534 and len(old)==len(code)
    remap=pack((k if k>=0 else n+~k for k in code),16)
    factors=pack(bad,144)
    high=0
    start=0
    num=0
    total=0
    end=n
    for u,k in enumerate(kept):
        e=old[k][0]
        if e*e<=T:break
        high+=1
        while old[kept[end-1]][0]*e<=T:end-=1
        while old[kept[start]][0]>e:start+=1
        num+=end-u
        total+=end-start
    stats=[len(old),n,high,num,total,sum(j<0 for j in code),branch_count,code.count(65535)]
    return b,ceiling,remap,factors,kept,stats

def run(src,db,out,limit):
    out.mkdir(exist_ok=True,parents=True)
    total=[0]*8
    count=active=0
    t=time.monotonic()
    for i,g in enumerate(data(src)):
        if i==deck.MATCH or i in deck.SCHUR or i in deck.DRY:continue
        _,_,old,info=unpack(db,i)
        if not old:continue
        count+=1
        D=gen.algebra(matrix(g))[0]
        b,c,r,f,ids,stats=condense(g,D,old,limit)
        if ids:active+=1
        obj=[D,b,c,r,f,ids,stats]
        file=out/f'g{i:04}.gz'
        file.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),compresslevel=2,mtime=0))
        print(i,*stats,round(time.monotonic()-t,2),flush=True)
        total=[u+v for u,v in zip(stats,total)]
    print('total',count,active,*total,round(time.monotonic()-t,2),flush=True)

def render(obj,old):
    D,b,c,r,f,ids,stats=obj
    tags=pack((old[k][1]for k in ids),108)
    dets=pack((old[k][0]for k in ids),144)
    return '⟨'+branchgen.render(b)+','+','.join(map(hex,[c,r,f,len(ids),tags,dets]))+'⟩'

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path);p.add_argument('db',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--limit',type=int,default=6)
    a=p.parse_args();run(a.src,a.db,a.out,a.limit)
