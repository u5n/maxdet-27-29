#!/usr/bin/env python3
"""Read and test the stored exclusion polynomials without the generator,
the quadratic root solver, or finite-field row reduction. Both the
compressed rational inverse and a dense integer inverse are checked.
This verifies exclusions for the tables supplied here, not coverage.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

ROOT=Path(__file__).resolve().parent


def require(cond):
    if not cond:
        raise ValueError("check failed")


def inverse_form(w,c):
    # Rational Gaussian elimination from the opposite end, followed by
    # direct verification against the expanded order-29 matrix.
    n=len(w)
    rows=[[Fraction(28*(i==j)+c[i][j]*w[j]) for j in range(n)]
          +list(map(Fraction,c[i])) for i in range(n)]
    for i in reversed(range(n)):
        j=next(j for j in range(i+1) if rows[j][i])
        rows[i],rows[j]=rows[j],rows[i]
        rows[i]=[x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if i!=j and rows[j][i]:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    d=lcm(*(x.denominator for r in rows for x in r[n:]))
    b=[[int(x*d) for x in r[n:]] for r in rows]
    labels=[a for a,m in enumerate(w) for _ in range(m)]
    indices=range(29)
    require(len(labels)==29)
    g=[[28*(i==j)+c[labels[i]][labels[j]] for j in indices] for i in indices]
    k=[[d*(i==j)-b[labels[i]][labels[j]] for j in indices] for i in indices]
    for i,r in enumerate(k):
        for j,s in enumerate(g):
            require(sum(x*y for x,y in zip(r,s))==28*d*(i==j))
    return b,d


def check(path):
    keys=[list(map(int,r.split())) for r in (path/'keys.txt').read_text().splitlines()]
    needed={i for i,key in enumerate(keys) if key[2]>6}
    stats=Counter()
    for line in (path/'separators.txt').read_text().splitlines():
        ix,*tail=line.split()
        alg=tail.pop(0) if path!=ROOT else 'F31'
        expected,*poly=map(int,tail)
        i=int(ix)
        needed.remove(i)
        _,_,n,*rest=keys[i]
        w=rest[:n]
        pairs=[(a,b) for a in range(n) for b in range(a+1)]
        require(len(poly)==len(pairs)+1 and alg in ('Z','F31'))
        edges=iter(rest[n:])
        c=[[1]*n for _ in w]
        for a,b in pairs:
            if a!=b:
                c[a][b]=c[b][a]=next(edges)
        require(next(edges,None) is None)
        B,d=inverse_form(w,c)
        goal=29*poly[0]+sum(t*(w[a]*w[b]*c[a][b]+28*w[a]*(a==b))
                                 for (a,b),t in zip(pairs,poly[1:]))
        if alg=='Z':
            require(goal<0)
        else:
            require(goal%31==1)
        coefs=[(a,b,B[a][b]+(B[b][a] if a!=b else 0)) for a,b in pairs]
        coefs=[z for z in coefs if z[2]]
        seen=0
        for u in product(*(range(-x,x+1,2) for x in w)):
            stats['box']+=1
            if (sum(u)-29)%4:continue
            if sum(z*u[a]*u[b] for a,b,z in coefs)!=d:continue
            seen+=1
            value=poly[0]+sum(t*u[a]*u[b] for (a,b),t in zip(pairs,poly[1:]))
            require(value>=0 if alg=='Z' else value%31==0)
        require(seen==expected)
        stats[alg]+=1
        stats['feasible']+=seen
    require(not needed)
    print(path.name,dict(stats),flush=True)


if __name__=='__main__':
    check(ROOT)
    check(ROOT/'Majority')
    print('Every stored exclusion polynomial passed a full-box check.')
