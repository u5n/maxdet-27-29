"""Schedule codimension-one tests only where they save terminal work.
The cost model affects efficiency. The Lean proofs are independent of it.
"""
from trim import *
import shortgen,proofs
from collections import Counter,defaultdict
from bisect import bisect_left
STARS={6761:26,6762:26,6763:26,6764:26,6765:26,6766:25,6767:26,6768:25,6769:25,6770:0,6771:25,6772:25,6773:25,6774:25,6775:25,6776:26,6777:26,6778:26,6779:26,6780:26}

def masks():
    slots=defaultdict(list)
    for name in ('mask','end'):
        with gzip.open(HERE/'diagnostics'/('trimmed-'+name+'.gz'),'rt')as f:
            for s in f:
                i,u,l=map(int,s.split()[:3])
                slots[i].append((u,l,name=='end'))
    return slots

def leaves(hint):
    return (hint.bit_length()-192+1359)//1360 if hint else 0

def test(g,i,path,cap,slots):
    old=unpack(path/'harvest',i)[2]
    D,_,_,_,_,ids,stats=unpack(path/'trim',i)
    oldn,n,h,_,m,_,_,_=stats
    f=shortgen.prepare(g,D,cap=cap)
    T=D*gen.T
    starts=[];ends=[];exps=[]
    first=0;last=n
    rows=[old[k]for k in ids]
    for k in range(h):
        e=rows[k][0]
        while rows[first][0]>e:first+=1
        while e*rows[last-1][0]<=T:last-=1
        starts.append(first);ends.append(last)
    assert sum(ends)-sum(starts)==m
    # A high address may remove an entire row in one step
    drop={}
    benefit=Counter()
    for u,l,t in slots:
        benefit[u]+=140 if t else 40
        benefit[l]+=140 if t else 40
    for k in range(h):
        if ends[k]-starts[k]+benefit[k]<2:continue
        hint=f(*rows[k])
        if hint and ends[k]-starts[k]+benefit[k]>=4*leaves(hint):drop[k]=hint
    # Each other address is touched at most once by each live row
    delta=[0]*(n+1)
    for k in range(h):
        if k in drop:continue
        delta[starts[k]]+=1;delta[ends[k]]-=1
    benefit=Counter()
    for u,l,t in slots:
        if u not in drop: benefit[l]+=140 if t else 40
    times=0
    for k in range(n):
        times+=delta[k]
        if k<h or times==0:continue
        saved=times+benefit[k]
        if saved<10:continue
        hint=f(*rows[k])
        if hint and saved>=5+5*leaves(hint):drop[k]=hint
    # Size and cost estimates
    high=h-sum(k<h for k in drop)
    code=[0]
    for k in range(n):code.append(code[-1]+(k not in drop))
    pairs=sum(code[ends[k]]-code[starts[k]] for k in range(h)if k not in drop)
    mask=term=0
    for u,l,t in slots:
        if u not in drop and l not in drop:
            if t:term+=1
            else:mask+=1
    assert all(leaves(x)in(1,2,4)for x in drop.values())
    return drop,[len(drop),sum(map(leaves,drop.values())),high,pairs,mask,term,sum(x.bit_length()for x in drop.values())]

def run(path,out,cap):
    profile=proofs.tasks()
    out.mkdir(exist_ok=True,parents=True)
    source=data(path/'gen')
    order=sorted((t[5],i)for i,t in profile.items()if t[5]>350 and i not in proofs.PILOT and i not in STARS)
    events=masks()
    sums=Counter()
    start=time.monotonic()
    for score,i in reversed(order):
        drop,stats=test(source[i],i,path,cap,events[i])
        tmp=out/f'.g{i:04}.gz'
        tmp.write_bytes(gzip.compress(json.dumps([drop,stats],separators=(',',':')).encode(),compresslevel=1,mtime=0))
        tmp.replace(out/f'g{i:04}.gz')
        print(i,*stats,round(time.monotonic()-start,2),flush=True)
        sums.update(dict(enumerate(stats)))
    print('total',len(order),*[sums[i]for i in range(7)],round(time.monotonic()-start,2))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--cap',type=int,default=256)
    a=p.parse_args()
    run(a.path,a.out,a.cap)
