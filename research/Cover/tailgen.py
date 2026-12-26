"""Generate proposals for all terminal jobs not covered at preflight.
For independent scheduling, each job includes copies of the raw sparse
matrix and its determinant. Both are checked for equality at assembly.
"""
from prune import *

def cutpoints(i,path,drop,events,limit):
    _,_,old,_=unpack(path/'harvest',i)
    D,_,_,_,_,ids,(_,n,h,_,m,*_)=unpack(path/'trim',i)
    T=D*gen.T
    costids=Counter()
    for k,l,t in events:
        if k not in drop and l not in drop:costids[k]+=165 if t else 65
    exp=[old[k][0] for k in ids]
    keep=[0]
    for k in range(n):keep.append(keep[-1]+(k not in drop))
    left=0;right=n
    spans=[]
    for k,e in enumerate(exp[:h]):
        while exp[left]>e:left+=1
        while e*exp[right-1]<=T:right-=1
        w=keep[right]-keep[left]
        spans.append(0 if k in drop else w+16+costids[k]+(right-left-w)//8)
    chunks=[];s=0
    for k,c in enumerate(spans):
        if s and s+c>limit:chunks.append(k);s=0
        s+=c
    return D,chunks

def job(lines,path,source,i,events,limit):
    drop,stats=unpack(path/'prune',i)
    drop={int(k):v for k,v in drop.items()}
    D,cuts=cutpoints(i,path,drop,events,limit)
    h,l,n,m,slots,terms,_=stats
    assert h==len(drop)
    size=5*l+16*n+m+65*slots+165*terms
    z=str(i).zfill(4)
    g=emit.raw(source[i])
    bits=sum(1<<k for k in drop)
    hs=','.join(hex((v<<16)+k) for k,v in sorted(drop.items()))
    lines+=[f'def core{z} : Raw := {g}',f'def vol{z} : Nat := {hex(D)}',f'def omit{z} : Nat := {hex(bits)}',
        f'def hints{z} : List Hint := [{hs}]','',
        f'theorem good{z} : p{z}.checkHints (sample core{z} vol{z}) omit{z} hints{z} = true := by decide +kernel','']
    final=f'theorem pass{z} : p{z}.ticks (sample core{z} vol{z}) omit{z} = true := '
    if not cuts:
        lines+=[final+'by decide +kernel','']
    else:
        prm=f'p{z} (atSample p{z} core{z} vol{z}) omit{z}'
        for j,(a,b)in enumerate(zip([0]+cuts,cuts)):
            lines+=[f'theorem part{z}_{j} : segment {prm} {a} {b-a} = true := by decide +kernel']
        lines+=[f'theorem last{z} : suffix {prm} {cuts[-1]} = true := by decide +kernel','']
        proof=f'last{z}'
        for j in reversed(range(len(cuts))): proof=f'(segments part{z}_{j} {proof})'
        lines+=[final+'assembled '+proof,'']
    return size,len(cuts)+1

def render(path,source,events,ids,out,limit):
    group=ids[0]//48
    assert all(i//48==group for i in ids)
    lines=['import Cover.Subtask',f'import Cover.Packets.J{group:03}','','namespace Upper29.Cover.Ends.Fast',
        'set_option maxHeartbeats 160000000','set_option maxRecDepth 24000','']
    rows=[job(lines,path,source,i,events[i],limit)for i in ids]
    lines+=['end Upper29.Cover.Ends.Fast','']
    name='T%04d'%ids[0]
    deck.save(out/(name+'.lean'),lines)
    print(name,*map(sum,zip(*rows)),*ids,flush=True)

def run(path,dest,chunk,limit):
    scores={int(v[0]):5*int(v[2])+16*int(v[3])+int(v[4])+65*int(v[5])+165*int(v[6])
        for line in (proofs.LOG/'prune.log').read_text().splitlines()if(v:=line.split())and v[0].isdigit()}
    expected={i for i,t in proofs.tasks().items()if t[5]>350 and i not in proofs.PILOT and i not in STARS}
    assert set(scores)==expected
    out=dest/'Tails';out.mkdir(exist_ok=True)
    rows=defaultdict(list);source=data(path/'gen');events=masks()
    for i in sorted(scores):rows[i//48].append(i)
    for group in sorted(rows):
        ids=[];w=0
        for i in rows[group]:
            c=scores[i]
            if ids and w+c>chunk:
                render(path,source,events,ids,out,limit)
                ids=[];w=0
            ids.append(i);w+=c
        if ids:render(path,source,events,ids,out,limit)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('--dest',type=Path,default=HERE)
    p.add_argument('--chunk',type=int,default=12000)
    p.add_argument('--limit',type=int,default=6500)
    a=p.parse_args()
    run(a.path,a.dest,a.chunk,a.limit)
