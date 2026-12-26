"""Emit packed triangular local obstruction witnesses checked by Global27.Obstruction.
All elimination and all static packing below are untrusted.
"""
from math import gcd, prod, isqrt

PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
def mark(p,x):
    assert x>0
    v=0
    while x%p==0:
        x//=p
        v=1-v
    if p==2:return ((x%8)//2+(2*v if x%8 in (3,5) else 0))%4
    if not v:return 0
    minus=(pow(x,(p-1)//2,p)==p-1)
    if p%4==3:return 3 if minus else 1
    return 2*int(minus)

def diagonalize(G):
    n=len(G)
    U=[list(map(int,row)) for row in G]
    T=[[int(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        for k in range(i):
            v=U[i][k]
            if v==0:continue
            u=U[k][k]
            g=gcd(u,v)
            u//=g;v//=g
            T[i]=[u*x-v*y for x,y in zip(T[i],T[k])]
            U[i]=[u*x-v*y for x,y in zip(U[i],U[k])]
            g=gcd(*T[i])
            if g>1:
                T[i]=[x//g for x in T[i]]
                assert not any(x%g for x in U[i])
                U[i]=[x//g for x in U[i]]
        assert not any(U[i][:i])
        assert T[i][i]>0 and U[i][i]>0
    pivots=[T[i][i]*U[i][i] for i in range(n)]
    den=prod(T[i][i] for i in range(n))
    num=prod(U[i][i] for i in range(n))
    assert num%den==0
    return T,pivots,num//den

def tile(G,T):
    n=len(G)
    h=max(abs(x)for row in T for x in row).bit_length()
    w=h+12
    assert n==27
    big=sum((x+(1<<h))<<(w*(n*i+n-1-j))for i,row in enumerate(T)for j,x in enumerate(row))
    small=sum((int(x)+32)<<(6*(n*i+j))for i,row in enumerate(G)for j,x in enumerate(row))
    return f'⟨{h},0x{big:x},0x{small:x}⟩'

def check(G):
    T,p,d=diagonalize(G)
    bad=[q for q in PRIMES if sum(mark(q,x)for x in p)%4]
    return bad,d,tile(G,T)

def parse(s):
    d,*data=map(int,s.split())
    assert len(data)==351
    G=[[27]*27 for _ in range(27)]
    k=0
    for i in range(27):
        for j in range(i):
            G[i][j]=G[j][i]=data[k]
            k+=1
    return G,d

def label(p):
    return 'Two.test' if p==2 else f'residue{p}.test'
