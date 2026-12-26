"""Regenerate exact 26-point continuation profiles, without quotienting the child.
Each emitted table records precisely one sorted profile per code, with no
assumed properties of the hash function beyond direct equality tests.
"""
from pathlib import Path
import gzip,collections,math,json,time,argparse
from prefix import gen,emit,HERE

def solve(cols):
    M=tuple(tuple(dict(c).get(j,0)for j in range(26))for c in cols)
    D,W,Z,lines,K=gen.algebra(M)
    calls=0
    leaves=0
    violations=collections.Counter()
    codes=[]
    ksum=list(map(sum,K))
    by=list(range(26))
    def visit(i, v, R, prev):
        nonlocal calls,leaves
        calls+=1
        u,s,p,c,same=lines[i]
        z=s+4*sum(t*u[j] for j,t in v)
        m=4*u[i]
        for t in range(-7,(prev if same else 6)+1):
            rem=R-c*(z+m*t)**2
            if rem<=0:continue
            new=[(i,t)]+v if t else v
            if i<25:
                visit(i+1,new,rem,t)
                continue
            leaves+=1
            E=rem+Z
            mask=0
            for j,row in enumerate(K):
                y=ksum[j]+4*sum(t*row[k]for k,t in new)
                if D*row[j]*E+W*y*y>W*D*D:mask|=1<<j
            if mask:
                violations[mask]+=1
                continue
            codes.append(sum((t+8)<<(4*i)for i,t in new))
    visit(0,[],29*W-Z,6)
    probes=[]
    while violations:
        _,j=max((sum(f for m,f in violations.items() if (m>>j)&1),j)for j in by)
        g=math.gcd(D,*K[j])
        u=[v//g for v in K[j]]
        probes.append((j,gen.pack(u),sum(u),D//g))
        violations={m:f for m,f in violations.items() if not(m>>j)&1}
    page=(D,W,Z,[(gen.pack(u),s,p,c,b)for u,s,p,c,b in lines],probes)
    return page,codes,calls,leaves

def generate(data,out,stop=None):
    src=emit.load(data,26)
    ids=[int(i) for i in (HERE.parent/'Global29/indices26.txt').read_text().split()]
    counts=collections.Counter()
    start=time.time()
    with gzip.open(out,'wt',compresslevel=2)as file:
        for n,i in enumerate(ids[:stop]):
            c=src[i]['g']
            page,keys,calls,leaves=solve(c)
            rec=dict(i=i,g=c,page=page,keys=keys,calls=calls,leaves=leaves)
            assert len(keys)==len(set(keys))
            print(json.dumps(rec,separators=(',',':')),file=file)
            counts.update(calls=calls,leaves=leaves,passed=len(keys),probes=len(page[-1]))
            if n%100==99 or n+1==len(ids):
                print(n+1,round(time.time()-start,2),dict(counts),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('src',type=Path)
    ap.add_argument('dest',type=Path)
    ap.add_argument('--limit',type=int)
    a=ap.parse_args()
    generate(a.src,a.dest,a.limit)
