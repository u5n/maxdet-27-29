"""Unscaled integer determinants of short Schur complements."""
from frontier import bareiss
from math import prod,lcm
from functools import lru_cache

def kernel(k,L):
    P=prod((6+r)*6**(r-1) for r in L)
    p=lcm(*(6+r for r in L))
    weights=tuple(p//(6+r) for r in L)
    w=sum(f*r for f,r in zip(weights,L))
    d=4*p-w
    D=d*(P//p)
    z=24*p*d
    masks=tuple(((1<<r)-1)<<sum(L[:i]) for i,r in enumerate(L))
    @lru_cache(None)
    def stats(mask):
        X=tuple((mask&m).bit_count() for m in masks)
        b=sum(x*f for x,f in zip(X,weights))
        a=sum(16*f*x*(r-x) for x,f,r in zip(X,weights,L))
        e=d*(672*p-24*w-a)-6*(4*b+4*p-2*w)**2
        return e,b,X
    @lru_cache(20000)
    def link(x,y):
        _,b,X=stats(x)
        _,c,Y=stats(y)
        s=sum(u*v*f for u,v,f in zip(X,Y,weights))
        return (6*w-24*(b+c)-16*s)*d+6*(4*b-w)*(4*c-w)+16*p*d*(x&y).bit_count()
    denominator=(4*z)**k
    def det(masks,signs):
        if k==2:
            x,y=masks
            q=(3 if signs[1]==1 else -1)*z-link(x,y)
            v=stats(x)[0]*stats(y)[0]-q*q
        else:
            A=[[0]*k for _ in range(k)]
            for i,x in enumerate(masks):
                A[i][i]=stats(x)[0]
                for j in range(i):
                    A[i][j]=A[j][i]=(3 if signs[i]>>j&1 else -1)*z-link(x,masks[j])
            v=bareiss(A)
        a,r=divmod(D*v,denominator)
        assert not r
        return a
    return det
