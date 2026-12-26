"""Exact emitter for both borders of a 27-point core.
The preliminary pass chooses the peak only. The scan below its reciprocal
must pass with the actual profiles and determinants before a proof applies.
"""
from pathlib import Path
import math,sys,collections,json,time,itertools,argparse
from prefix import emit,gen,HERE
from tables import prime
sys.path.insert(0,str(HERE.parent/'Global29'))
import localgen,rankgen
sys.set_int_max_str_digits(0)

def gate(g):
    f=next((i for i,col in enumerate(g[:26])if col),26)
    if f<2:return (0,0,0,0)
    for k in range(27-f,-1,-1):
        t=next((j for j in range(2,f+1)if 28*(2*j+k+3-31)-j*j>=-1),None)
        if t is None:break
        witness=rankgen.witnesses(g,k)
        if witness is not None:return f,t,k,witness
    return (0,0,0,0)

def solve(g,primes=localgen.PRIMES):
    M=tuple(tuple(dict(c).get(j,0)for j in range(27))for c in g)
    cap=gate(g)
    f,r,_,_=cap
    D,W,Z,lines,K=gen.algebra(M)
    packed=[(gen.pack(u),s,p,c,same)for u,s,p,c,same in lines]
    screen=localgen.screen((D,W,Z,packed,[]),primes)
    calls=0
    leaves=0
    active=0
    violations=collections.Counter()
    sums=list(map(sum,K))
    v=[0]*27
    out=[]
    def visit(i,sparse,R,tag,uniform):
        nonlocal calls,leaves,active
        if i==f and f and any(v[j]==v[j+r-1]for j in range(f+1-r)):
            if v[0]!=v[f-1]:return
            uniform=True
        calls+=1
        u,s,_,c,same=lines[i]
        z=s+4*sum(t*u[j]for j,t in sparse)
        m=4*u[i]
        hi=v[i-1] if same else 6
        for t in range(hi if (uniform and same)else -7,hi+1):
            rem=R-c*(z+m*t)**2
            if rem<=0:continue
            v[i]=t
            new=[(i,t)]+sparse if t else sparse
            code=16*tag+t+7
            if i<26:
                visit(i+1,new,rem,code,uniform)
                continue
            leaves+=1
            E=rem+Z
            e=D*E//W
            assert W*e==D*E
            if not localgen.allow(screen,e):continue
            active+=1
            mask=0
            for j,row in enumerate(K):
                y=sums[j]+4*sum(t*row[k]for k,t in new)
                if row[j]*e+y*y>D*D:
                    mask|=1<<j
                    if initial:break
            if mask:violations[mask]+=1
            else:out.append((e,code))
    initial=True
    visit(0,[],29*W-Z,0,False)
    peak=max((e for e,_ in out),default=0)
    if peak:
        Z=gen.T*W//peak
    assert D*Z**2<=gen.T*W**2 and peak*Z<=gen.T*W
    calls=leaves=active=0
    violations.clear();out=[]
    initial=False
    visit(0,[],29*W-Z,0,False)
    out.sort(reverse=True)
    assert not out or out[0][0]==peak
    assert len(set(z for e,z in out))==len(out)
    probes=[]
    while violations:
        _,j=max((sum(f for m,f in violations.items() if (m>>j)&1),j)for j in range(27))
        div=math.gcd(D,*K[j])
        u=[v//div for v in K[j]]
        probes.append((j,gen.pack(u),sum(u),D//div))
        violations={m:f for m,f in violations.items()if not(m>>j)&1}
    return dict(g=g,gate=cap,page=[D,W,Z,packed,probes],screen=screen,peak=peak,profiles=out,
                calls=calls,leaves=leaves,active=active)

def register(profiles):
    keys=[z for e,z in profiles]
    n=len(keys)
    assert n<65536 and all(0<e<2**144 and 0<=z<2**108 for e,z in profiles)
    if n==0:return (0,1,1,0,0,0,0)
    dets=sum(e<<(144*i)for i,(e,z)in enumerate(profiles))
    tags=sum(z<<(108*i)for i,(e,z)in enumerate(profiles))
    groups=prime(n+1)
    base=prime(2*n+11)
    while True:
        by=[[]for _ in range(groups)]
        for j,z in enumerate(keys):by[z%groups].append((z,j))
        cur=[None]*n
        dis=[0]*groups
        find=0
        for k,row in sorted(enumerate(by),key=lambda x:-len(x[1])):
            if not row:break
            if len(row)==1:
                z,j=row[0]
                while cur[find] is not None:find+=1
                dis[k]=(find-z%base)%n
                cur[find]=j
            else:
                pos=[(z%base%n,h)for z,h in row]
                if len({z for z,h in pos})<len(row):break
                for j in range(n):
                    if all(cur[(i+j)%n] is None for i,h in pos):
                        dis[k]=j
                        for i,h in pos:cur[(i+j)%n]=h
                        break
                else:break
        if all(z is not None for z in cur):
            assert all(cur[(z%base+dis[z%groups])%n]==j for j,z in enumerate(keys))
            return (n,groups,base,sum(x<<(16*i)for i,x in enumerate(dis)),
                    sum(x<<(16*i)for i,x in enumerate(cur)),tags,dets)
        base=prime(base+1);groups=prime(groups+2)

def render(i,a):
    s=f's{i:04}'
    return [f'noncomputable def {s} : Sheet :=',
       '  '+emit.tup([emit.raw(a['g']),emit.tup(map(hex,a['gate'])),
        localgen.render(a['screen']),emit.page(a['page']),a['peak'],
        emit.tup(map(hex,register(a['profiles'])))]),
       emit.proof(s+'_ok',f'{s}.ok fit27 {i}'),'']

def intro():return ['import Cover.Front','import Cover.Fit27','',
         'namespace Upper29.Cover.Ends','set_option maxRecDepth 20000','set_option maxHeartbeats 80000000','']

def write(dest,records):
    lines=intro()
    for i,a in records:lines+=render(i,a)
    lines+=['end Upper29.Cover.Ends','']
    dest.write_text('\n'.join(lines))

def data(src):
    x=json.loads((src/'s27.json').read_text())
    ids=list(map(int,(src/'passed27.txt').read_text().split()))
    return [x[i]['g']for i in ids]

def info(a):
    D=a['page'][0]
    threshold=gen.T*D
    n=len(a['profiles'])
    m=n
    count=pairs=0
    for i,(e,z)in enumerate(a['profiles']):
        if e*e<=threshold:break
        count+=1
        while m>i and a['profiles'][m-1][0]*e<=threshold:m-=1
        pairs+=m-i
    return [a['calls'],a['leaves'],a['active'],len(a['page'][-1]),n,count,pairs]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('src',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--indices',nargs='+',type=int)
    p.add_argument('--limit',type=int,default=8084)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--probe',action='store_true')
    opt=p.parse_args();src=data(opt.src);opt.dest.mkdir(exist_ok=True,parents=True)
    counts=collections.Counter()
    entered=time.time()
    indices=opt.indices or list(range(opt.first,opt.limit))
    for i in indices:
        if i==44:continue
        a=solve(src[i])
        stats=info(a)
        if opt.probe:write(opt.dest/f'X{i:04}.lean',[(i,a)])
        print(i,round(time.time()-entered,2),*stats,flush=True)
