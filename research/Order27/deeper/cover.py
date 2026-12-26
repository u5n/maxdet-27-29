"""Direct permutation checks and odd-prime diagonal obstructions."""
from collections import defaultdict
from math import isqrt
import gzip

def read(file):
    with gzip.open(file,'rt') as src:
        for line in src:
            x,*w=map(int,line.split())
            assert len(w)==351 and isqrt(x)**2==x
            G=[[27]*27 for i in range(27)]
            stream=iter(w)
            for i in range(27):
                for j in range(i):G[i][j]=G[j][i]=next(stream)
            yield isqrt(x),G

def key(G):
    return tuple(sorted(tuple(sorted(row)) for row in G))

def quotient(G):
    classes=defaultdict(list)
    for i,row in enumerate(G):
        a=row.copy();a[i]=3
        classes[tuple(a)].append(i)
    parts=list(classes.values())
    B=[[G[a[0]][b[0]] for b in parts] for a in parts]
    return parts,B

def iso(G,H):
    P,B=quotient(G)
    Q,C=quotient(H)
    n=len(B)
    if len(C)!=n:return None
    labels=list(map(len,P))+list(map(len,Q))
    for _ in range(n):
        vectors=[]
        for h,A in enumerate([B,C]):
            v=labels[n*h:n*(h+1)]
            for i,row in enumerate(A):
                vectors.append((v[i],tuple(sorted(zip(row,v)))))
        names={x:j for j,x in enumerate(sorted(set(vectors)))}
        nxt=[names[x] for x in vectors]
        if sorted(nxt[:n])!=sorted(nxt[n:]):return None
        if len(set(labels))==len(names):break
        labels=nxt
    cand=[[j for j in range(n) if nxt[i]==nxt[n+j]] for i in range(n)]
    order=sorted(range(n),key=lambda i:len(cand[i]))
    mapping={}
    def visit(t):
        if t==n:
            ans=[None]*27
            for i,j in mapping.items():
                for x,y in zip(P[i],Q[j]):ans[x]=y
            assert sorted(ans)==list(range(27))
            assert all(G[i][j]==H[ans[i]][ans[j]] for i in range(27) for j in range(27))
            return ans
        i=order[t]
        for j in cand[i]:
            if j in mapping.values():continue
            if any(B[i][u]!=C[j][v] for u,v in mapping.items()):continue
            mapping[i]=j
            ans=visit(t+1)
            if ans is not None:return ans
            del mapping[i]
        return None
    return visit(0)

def factors(G):
    A=[row[:] for row in G]
    old=1
    for i in range(27):
        pivot=A[i][i]
        assert pivot>0
        yield old*pivot
        for j in range(i+1,27):
            for k in range(i+1,27):
                z,r=divmod(pivot*A[j][k]-A[i][k]*A[j][i],old)
                assert not r
                A[j][k]=z
        old=pivot

def obstruction(G):
    values=list(factors(G))
    for p in [3,11,5,7,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,367]:
        assert p%2==1 and p>2 and all(p%u for u in range(2,isqrt(p)+1))
        mark=0
        for a in values:
            v=0
            while a%p==0:
                a//=p
                v^=1
            if v:
                b=pow(a,(p-1)//2,p)
                assert b in (1,p-1)
                mark+=(1 if b==1 else -1) if p%4==3 else int(b!=1)
        if mark%(4 if p%4==3 else 2):return p
    return 0
