#!/usr/bin/env python3
"""Verify a two-way permutation alignment of the threshold-343 terminal lists.

One side is the Lean input table after the C++ local-symbol filter.
The other is produced by running the original repository's C++ code.
Every emitted permutation maps the index of the Lean node to the C++ node.
The alignment is an external diagnostic, independent of the Lean theorem.
"""
import ast,hashlib,math,re,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
N=29
def need(test):
    if not test: raise ValueError('invalid comparison')
def raw():
    data=(HERE.parent/'Upper29/Nodes.lean').read_text()
    for k,(j,z) in enumerate(re.findall(r'def g29_(\d+) : Raw := ⟨(.+)⟩',data)):
        need(k==int(j))
        rows=ast.literal_eval(z)
        need(len(rows)==N)
        a=[]
        for i,row in enumerate(rows):
            w=dict(row)
            need(len(w)==len(row) and all(0<=j<N and j!=i for j in w))
            a.append(tuple(29 if i==j else 1+4*w.get(j,0) for j in range(N)))
        need(a==list(zip(*a)))
        yield a
def cpp(path):
    for row in path.read_text().splitlines():
        d,*nums=map(int,row.split())
        need(math.isqrt(d)**2==d and d>=7**30 and len(nums)==406)
        it=iter(nums)
        a=[[29]*N for _ in range(N)]
        for i in range(N):
            for j in range(i): a[i][j]=a[j][i]=next(it)
        yield list(map(tuple,a))
def names(a):
    tag=[0]*N
    for _ in range(N):
        sig=[(tag[i],tuple(sorted((tag[j],w) for j,w in enumerate(row) if w!=1))) for i,row in enumerate(a)]
        ids={k:i for i,k in enumerate(sorted(set(sig)))}
        new=[ids[k]for k in sig]
        if new==tag:break
        tag=new
    return sig
def perm(a,b,sa,sb):
    if sorted(sa)!=sorted(sb):return
    possible=[[j for j in range(N) if sa[i]==sb[j]]for i in range(N)]
    order=sorted(range(N),key=lambda i:len(possible[i]))
    p=[None]*N
    def visit(k):
        if k==N:return True
        i=order[k]
        for j in possible[i]:
            if j in p:continue
            if all(a[i][u]==b[j][p[u]] for u in order[:k]):
                p[i]=j
                if visit(k+1):return True
                p[i]=None
        return False
    if visit(0):
        need(sorted(p)==list(range(N)) and all(a[i][j]==b[p[i]][p[j]] for i in range(N) for j in range(N)))
        return p
def cover(A,B):
    sa=list(map(names,A));sb=list(map(names,B))
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            p=perm(a,b,sa[i],sb[j])
            if p is not None:
                yield i,j,p
                break
        else:raise ValueError('No image for '+str(i))
def minors(a):
    # Bareiss recurrence over Z, using the actual (unscaled) minors.
    b=list(map(list,a));d=1;yield d
    for i in range(N):
        p=b[i][i]
        need(p>0)
        for j in range(i+1,N):
            for l in range(i+1,N):
                v=b[j][l]*p-b[j][i]*b[i][l]
                need(v%d==0)
                b[j][l]=v//d
        d=p
        yield d

def unit(a,p):
    k=0
    while a%p==0:k+=1;a//=p
    return k,a

def hilbert(a,b,p):
    i,u=unit(a,p);j,v=unit(b,p)
    if p==2:
        z=(u-1)//2*((v-1)//2)+i*((v*v-1)//8)+j*((u*u-1)//8)
        return (-1)**(z%2)
    def legendre(t):return 1 if pow(t,(p-1)//2,p)==1 else -1
    return (-1)**((i*j*(p-1)//2)%2)*legendre(u)**j*legendre(v)**i

def obstruction(a):
    ds=list(minors(a))
    need(ds[-1]%2**56==0 and math.isqrt(ds[-1])**2==ds[-1])
    # Consecutive ratio is equivalent modulo rational squares to the product.
    return [p for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
            if math.prod(hilbert(u,u*v,p)for u,v in zip(ds,ds[1:]))==-1]

def main():
    path=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'343.txt'
    A,B=list(raw()),list(cpp(path))
    print('Lean terminal rows',len(A),'C++ terminal rows',len(B))
    print('C++ file SHA256',hashlib.sha256(path.read_bytes()).hexdigest())
    retained=[]
    for i,a in enumerate(A):
        negative=obstruction(a)
        if negative:print('local exclusion',i,'at',*negative)
        else:retained.append(i)
    print('locally retained Lean inputs',len(retained))
    need(all(not obstruction(b)for b in B))
    F=[A[i]for i in retained]
    for i,j,p in cover(F,B):print('Lean->C++',retained[i],j,*p)
    for j,i,p in cover(B,F):print('C++->Lean',j,retained[i],*p)
    print('PASS both directions, explicit permutations checked entrywise')
if __name__=='__main__':main()
