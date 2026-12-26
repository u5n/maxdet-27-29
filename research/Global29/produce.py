"""Generate oriented rejection proposals. Python integers only.
Lean verifies each arithmetic operation needed for the theorem separately.
"""
import argparse
import datetime
import hashlib
import math
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
GOAL=1188957517256767569920**2
SCALE=1048576

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')

def load_bank(r):
    path=ROOT/'Cover'/f'Bank{r}.lean'
    data=path.read_text()
    tree={}
    for name,line in re.findall(r'noncomputable def (n\d+|root) : Bank := (.*)',data):
        toks=iter(re.findall(r'\.fork|\.leaf|n\d+|-?\d+',line))
        def parse():
            word=next(toks)
            if word=='.fork':
                return parse(),parse()
            if word=='.leaf':
                return int(next(toks))
            return tree[word]
        tree[name]=parse()
        assert next(toks,None) is None
    N=int(re.search(r'Layer := ⟨(\d+),',data).group(1))
    def get(i):
        t=tree['root']
        while isinstance(t,tuple):
            t=t[i&1]
            i>>=1
        return t
    return [get(j) for j in range(N)]

def decode(r,z):
    cols=[[] for _ in range(r)]
    k=0
    while z:
        u=(z+8)%16-8
        z=(z-u)//16
        if u:
            a=math.isqrt(k)
            d=k-a*a
            x,y=(d,a) if d<a else (a,d-a)
            assert 0<=x<r and 0<=y<r and x!=y
            cols[r-1-y].append((r-1-x,u))
        k+=1
    return [sorted(c) for c in cols]

def encode_cols(cols):
    out=0
    for j,col in enumerate(cols):
        assert len(col)<=5
        for k,(i,v) in enumerate(col):
            assert -3<=v<=3 and 0<=i<32 and v!=0
            out|= (i+32*(v+4)) << (40*j+8*k)
    return out

def primitive(row):
    d=math.gcd(*row)
    assert d
    return row if d==1 else [x//d for x in row]

def encode_row(row):
    a=primitive(row)
    w=max(abs(x).bit_length() for x in a)+1
    assert 1<=w<=128
    return (w-1)+sum((x+(1<<(w-1))) << (7+w*k) for k,x in enumerate(a))

def elimination(C,f):
    """Exact adjugate recurrence on the invariant subspace of vectors
    constant on the f old isolated coordinates. The remaining f−1
    dimensions each contribute 28 to the determinant."""
    d=28+f
    A=[[1]]
    rows=[]
    for i,row in enumerate(C):
        last=[1]+[1+4*x for x in row[:i]]
        u=[-sum(v*a for v,a in zip(last,col)) for col in zip(*A)]
        v=[f*u[0]]+u[1:]
        D=29*d+sum(x*y for x,y in zip(v,last))
        assert D>0
        rows.append(encode_row(u+[d]))
        A=[[(D*a+x*y)//d for a,y in zip(line,u)]+[x] for line,x in zip(A,v)]+[u+[d]]
        d=D
    i=max(range(1,len(A)),key=lambda j:A[j][j])
    hi=ceildiv(d*SCALE,A[i][i])
    return d*28**(f-1),rows,encode_row(A[i]),f+i-1,hi

def pinned(C):
    """Find independently verifiable rational coordinate vectors."""
    n=len(C)
    M=[row+[int(i==j) for j in range(n)] for i,row in enumerate(C)]
    k=0
    for j in range(n):
        i=next((l for l in range(k,n) if M[l][j]),None)
        if i is None:continue
        M[i],M[k]=M[k],M[i]
        piv=M[k]
        for l,row in enumerate(M):
            if l==k or not row[j]:continue
            M[l]=primitive([piv[j]*x-row[j]*y for x,y in zip(row,piv)])
        k+=1
    bits=0
    count=0
    for row in M[:k]:
        ii=[i for i,x in enumerate(row[:n]) if x]
        if len(ii)==1:
            i=ii[0]
            if any(x< -128 or x>127 for x in row[n:]):continue
            count+=1
            for j,x in enumerate(row[n:]):
                bits |= (x+128) << (8*(i*n+j))
    return count,bits

def ceildiv(x,y):
    return -((-x)//y)

def root(x,p):
    a=0
    b=1<<(x.bit_length()//p+1)
    while b-a>1:
        m=(a+b)//2
        if m**p<=x:a=m
        else:b=m
    return a

def charge(f,n,b,k,q):
    s=f+8*k-12*q
    v=f+16*k-8*q
    gap=max(0,min(28+f-s,3*(28+f)+s))
    return ((28+f)*v-s*s)*b+28*(n*gap)**2

def prices(p,f,n,b,m,D,hi):
    a=28+f
    M=GOAL*SCALE**p//D
    lo=M//hi**(p-1)
    avg=root(M,p)
    stop=max(0,ceildiv((29*SCALE-lo)*a-SCALE*f,8*SCALE))
    loss=[]
    for k in range(stop):
        cost=min(charge(f,n,b,k,q) for q in range((k+1)//2,k+1))
        entry=29*SCALE-SCALE*cost//(28*a*b)
        if entry>lo:loss.append((k,max(0,hi-entry)))
    if m+p<=1:return None
    low=0
    high=10**16
    for l in range(p+1):
        t=28*(p-l+1)//(m+p-1)
        need=max(f-t,2*f-(l+2)*t)
        for k,z in loss or [(0,10**16)]:
            lhs=need-l*k
            rhs=p*(hi-avg)-l*z
            if lhs>0:low=max(low,ceildiv(rhs,lhs))
            if lhs<0:high=min(high,rhs//lhs)
            if lhs==0 and rhs>0:return None
    if low>high:return None
    slope=low
    shift=max((slope*k-z for k,z in loss),default=-10**16)
    return hi,lo,avg,slope,shift,stop

def proposal(r,z):
    g=decode(r,z)
    f=next((j for j,x in enumerate(g) if x),r)
    n=r-f
    if f==0 or n==0:return None
    cols=encode_cols(g[f:])
    C=[[0]*n for _ in range(n)]
    mass=28*n*(28+r)
    for j,col in enumerate(g[f:]):
        for i,v in col:
            C[i-f][j]=v
            mass+=4*(28+f)*abs(v)
    assert all(C[i][j]==C[j][i] for i in range(n) for j in range(n))
    D,rows,probe,index,hi=elimination(C,f)
    m,bits=pinned(C)
    rates=prices(29-r,f,n,mass,m,D,hi)
    if rates is None:return None
    return f,n,cols,D,rows,probe,index,bits,rates

def put(x):
    return f'({x})' if x<0 else str(x)

def show(proof):
    f,n,cols,D,rows,probe,index,bits,rates=proof
    rowstr=','.join(hex(x) for x in rows)
    ratestr=','.join(put(x) for x in rates)
    return f'⟨{f},{n},{hex(cols)},{D},[{rowstr}],{hex(probe)},{index},{hex(bits)},⟨{ratestr}⟩⟩'

def header(r):
    return f"""import Cover.Bank{r}
import Global29.Check

namespace Global29
open Upper29.Cover
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
"""

def bench(ks,dst,r):
    data=header(r)
    for i,z in enumerate(ks):
        proof=proposal(r,z)
        if proof is not None:
            data+=f'\nnoncomputable def v_{i} : Cert := {show(proof)}\n'
            data+=f'theorem ok_{i} : v_{i}.check bank{r} {r} {i} = true := by decide +kernel\n'
    dst.write_text(data+'\nend Global29\n')
    print(now(),dst,'terms',data.count('theorem'),'size',len(data))


def remaining(keys,r,dest):
    text=['import Cover.Kernel','','namespace Global29','open Upper29.Cover','',f'namespace Left{r}']
    counter=0
    def node(ks):
        nonlocal counter
        if len(ks)==1:return f'(.leaf {put(ks[0])})'
        a,b=node(ks[::2]),node(ks[1::2])
        v=f'(.fork {a} {b})'
        if len(ks)<64:return v
        name=f'n{counter}'
        counter+=1
        text.append(f'noncomputable def {name} : Bank := {v}')
        return name
    t=node(keys)
    text += [f'noncomputable def root : Bank := {t}',f'end Left{r}','',
        f'noncomputable def left{r} : Layer := ⟨{len(keys)},Left{r}.root⟩','','end Global29','']
    (dest/f'Left{r}.lean').write_text('\n'.join(text))

def write_shard(data,r,start,l,chunk,dest):
    text=header(r).replace('Global29.Check',f'Global29.Left{r}\nimport Global29.Slice')
    for j in range(0,len(data),chunk):
        i=j+start
        group=data[j:j+chunk]
        entries=['none' if q is None else 'some '+show(q) for q in group]
        txt=',\n  '.join(entries)
        text+=f'\nnoncomputable def s{r}_{i} : List (Option Cert) := [\n  {txt}]\n'
        text+=f'theorem ok{r}_{i} : slice bank{r} left{r} {r} {i} {l} {len(group)} s{r}_{i} = true := by decide +kernel\n'
        l+=group.count(None)
    (dest/'Pages'/f'P{r}_{start:05}.lean').write_text(text+'\nend Global29\n')

def generate(r,keys,dest):
    dest.mkdir(exist_ok=True)
    (dest/'Pages').mkdir(exist_ok=True)
    block,chunk=64,4
    survivors=[]
    origin=[]
    for i in range(0,len(keys),block):
        values=keys[i:i+block]
        data=[proposal(r,z) for z in values]
        write_shard(data,r,i,len(survivors),chunk,dest)
        for j,p in enumerate(data):
            if p is None:
                survivors.append(values[j])
                origin.append(str(i+j))
        if (i//block)%64==0:print(now(),'covered',i+len(values),'kept',len(survivors),flush=True)
    remaining(survivors,r,dest)
    (dest/f'indices{r}.txt').write_text('\n'.join(origin)+'\n')
    print(now(),'source',len(keys),'kept',len(survivors),'rejected',len(keys)-len(survivors))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-r',type=int,default=26)
    parser.add_argument('--bench',type=Path)
    parser.add_argument('--limit',type=int)
    parser.add_argument('--dest',type=Path,default=HERE)
    args=parser.parse_args()
    ks=load_bank(args.r)
    if args.limit:ks=ks[:args.limit]
    if args.bench:bench(ks,args.bench,args.r)
    else:
        assert args.limit is None,'a limit is only for benchmarking'
        generate(args.r,ks,args.dest)
