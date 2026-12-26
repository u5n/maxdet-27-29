#!/usr/bin/env python3
"""Exact external check of deletion layers 4 through 6 for order 27.

These are supplemental mathematical experiments. No Lean declaration
depends on this script. The companion C++ filter only discards provably
small or ineligible branches. Python checks terminal determinants and exact distances as described
in the accompanying note.
"""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import lcm,prod,comb

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

R=198087192576
BASE={4:40993657367579217100800,5:40745658448315621785600,6:40473741836494213632000}
SCALE=65536

def parts(n,r=None):
    if not n:yield ();return
    r=n if r is None else min(r,n)
    for s in range(1,r+1):
        for q in parts(n-s,s):yield q+(s,)

def profiles(L,p,w,d,bound_product,k):
    """Enumerate active columns. First find the best permissible energy."""
    li=tuple((r,p//(6+r)) for r in L)
    const=d*(672*p-24*w)
    def visit(i,a,b,X,cut):
        if i==len(L):
            if not any(X) or sum(x>0 for x in X)==1 and all(not x or x==r for x,r in zip(X,L)):
                return
            F=const-d*a-6*(4*b+4*p-2*w)**2
            if cut(F):
                yield F,b,X
            return
        r,f=li[i]
        for x in range(r+1):
            aa=a+16*f*x*(r-x)
            bb=b+f*x
            F=const-d*aa-6*max(0,4*bb+4*p-2*w)**2
            if cut(F):
                yield from visit(i+1,aa,bb,X+(x,),cut)
    R=bound_product
    if const**k<R:return []
    best=max((a for a,_,_ in visit(0,0,0,(),lambda t:t>0 and t**k>=R)), default=0)
    if not best:return []
    bound=(R+best**(k-1)-1)//best**(k-1)
    return sorted(visit(0,0,0,(),lambda t:t>=bound),reverse=True)

def bareiss(G):
    A=[row[:] for row in G]
    u=1
    for k in range(len(A)-1):
        v=A[k][k]
        assert v>0
        for i in range(k+1,len(A)):
            z=A[i][k]
            for j in range(k+1,len(A)):
                q,w=divmod(v*A[i][j]-z*A[k][j],u)
                assert not w
                A[i][j]=q
        u=v
    return A[-1][-1]

def depth(G):
    bad=[(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(range(27),3)
         if sum(G[u][v]==3 for u,v in ((i,j),(j,k),(i,k)))==2]
    bad.extend((1<<i)|(1<<j) for i,j in combinations(range(27),2) if G[i][j] not in (-1,3))
    @lru_cache(None)
    def rec(mask):
        for e in bad:
            if mask&e:continue
            return 1+min(rec(mask|(1<<i)) for i in range(27) if e&(1<<i))
        return 0
    return rec(0)

def signature(G):
    rest=set(range(27))
    res=[]
    while rest:
        x=rest.pop();front=[x];degrees=[]
        while front:
            x=front.pop()
            adj={y for y in range(27) if G[x][y]==3}
            degrees.append(len(adj))
            front.extend(adj&rest)
            rest-=adj
        res.append(tuple(sorted(degrees)))
    return tuple(sorted(res))

def actual(L,masks,edges):
    G=[[27 if i==j else -1 for j in range(27)] for i in range(27)]
    c=0
    for r in L:
        for i,j in combinations(range(c,c+r),2):
            G[i][j]=G[j][i]=3
        c+=r
    for i,(m,E) in enumerate(zip(masks,edges)):
        for j in range(c):
            if m>>j&1:G[j][i+c]=G[i+c][j]=3
        for j,t in enumerate(E):
            G[i+c][j+c]=G[j+c][i+c]=t
    return G

C=(4,4,4,5,5,5)
def graph(mask,L=C):
    G=[[27 if i==j else -1 for i in range(27)] for j in range(27)]
    k=0
    for r,m in zip(L,mask):
        for i in range(r):
            for j in range(i):
                if j%2==0 and j<2*m and i==j+1:continue
                G[k+i][k+j]=G[k+j][k+i]=3
        k+=r
    assert k==27
    return G

def prepare(f,k,base):
    active={}
    total=Counter()
    for j,L in enumerate(parts(27-k)):
        total['cores']+=1
        P=prod((6+r)*6**(r-1) for r in L)
        p=lcm(*(6+r for r in L))
        assert P%p==0 and p<=360360
        w=sum(r*(p//(6+r)) for r in L)
        d=4*p-w
        D=d*(P//p)
        assert D>0
        z=24*p*d
        T=base*(4*z)**k
        cols=profiles(L,p,w,d,(T+D-1)//D,k)
        if not cols:continue
        bound=(base*(4*SCALE)**k+D-1)//D
        assert (27*SCALE)**k<2**127 and bound<=(27*SCALE)**k
        print(j,k,len(L),len(cols),p,w,d,z,bound,file=f)
        print(*L,file=f)
        for a,b,X in cols:
            print(a,b,*X,file=f)
        active[j]=L
        total['profiles']+=len(cols)
        total['raw']+=comb(len(cols)+k-1,k)
    print('distance',k,'cutoff',base,'cores',total['cores'],'active',len(active),flush=True)
    print('profiles',total['profiles'],'raw multisets',total['raw'],flush=True)
    return active
