"""Partition large searches into certified consecutive prefix buckets.
Precise scores affect only the amount of work devoted to one reduction.
"""
from harvest import *
SCHUR={8,11,41,43,44,48,51,92,93}
def costs(a):
    f,r,_,_=a['gate']
    D,W,Z,lines,probes=a['page']
    columns=[[]for _ in range(27)]
    v=[0]*27
    def visit(i,sparse,R,tag,uniform):
        if i==f and f and any(v[j]==v[j+r-1]for j in range(f+1-r)):
            if v[0]!=v[f-1]:
                columns[i].append((tag,1));return 1
            uniform=True
        bits,s,_,c,same=lines[i]
        def at(j):return ((bits>>(64*j))&((1<<64)-1))-(1<<63)
        z=s+4*sum(t*at(j)for j,t in sparse)
        m=4*at(i)
        hi=v[i-1] if same else 6
        score=1
        for t in range(hi if (uniform and same)else -7,hi+1):
            rem=R-c*(z+m*t)**2
            if rem<=0:continue
            v[i]=t
            new=[(i,t)]+sparse if t else sparse
            code=16*tag+t+7
            if i<26:score+=visit(i+1,new,rem,code,uniform)
            else:
                score+=2
                E=rem+Z
                if localgen.allow(a['screen'],D*E//W):score+=3
        columns[i].append((tag,score))
        return score
    score=visit(0,[],29*W-Z,0,False)
    return score,columns

def schedule(a,limit):
    total,tree=costs(a)
    work=None
    extra=0
    for depth,sub in enumerate(tree):
        base=extra;extra+=len(sub)
        if depth==0:continue
        peak=max(v for k,v in sub)
        cap=max(peak,limit-base)
        if base>limit and work is not None:break
        cuts=[];v=0;largest=0
        for j,x in sorted(sub):
            if v and v+x>cap:cuts.append(j);largest=max(largest,v);v=0
            v+=x
        largest=max(largest,v)+base
        trial=(largest+base//2+800*len(cuts),largest,depth,cuts,base)
        if work is None or trial<work:work=trial
        if peak+base<=limit and trial[1]<=limit:break
    _,largest,depth,cuts,base=work
    return depth,cuts,total,largest,base

def one(src,out,dest,i,limit):
    a=inflate(src,out,i)
    depth,cuts,total,largest,base=schedule(a,limit)
    name=f's{i:04}'
    lines=intro()
    lines[0]='import Cover.Partition'
    lines+=render(i,a)[:2]
    lines+=[emit.proof(name+'_init',f'{name}.init fit27 {i}')]
    parts=[]
    for k,(lo,hi) in enumerate(zip([0]+cuts,cuts+[0])):
        part=f'{name}_p{k}'
        lines+=[emit.proof(part,f'{name}.part {depth} ({lo},{hi})')]
        parts.append(part)
    proof='True.intro'
    for part in reversed(parts):
        proof=f'⟨{part},{proof}⟩'
    lines+=['',f'theorem {name}_ok : {name}.ok fit27 {i} = true := by',
       f'  apply Sheet.pieces {depth} {cuts} {name}_init',
       '  simp only [buckets,List.all_cons,List.all_nil,Bool.and_eq_true]',
       f'  exact {proof}','','end Upper29.Cover.Ends','']
    p=dest/f'H{i:04}.lean'
    text='\n'.join(lines)
    if not p.exists()or text!=p.read_text():p.write_text(text)
    print(i,depth,len(parts),total,largest,base,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--dest',type=Path,default=HERE/'Sheets');p.add_argument('--indices',type=int,nargs='+')
    p.add_argument('--plan',type=Path);p.add_argument('--limit',type=int,default=9600)
    p.add_argument('--lower',type=int,default=24001);p.add_argument('--upper',type=int,default=10**9)
    a=p.parse_args()
    src=data(a.src);a.dest.mkdir(parents=True,exist_ok=True)
    ids=a.indices
    if not ids:
        ids=[int(q[0])for t in a.plan.read_text().splitlines()if len(q:=t.split())==4 and a.lower<=int(q[2])<=a.upper]
    for i in ids:
        if i not in SCHUR:one(src,a.out,a.dest,i,a.limit)

