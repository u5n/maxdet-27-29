"""Exact Python emitter for one-point search proofs. No library outside Python is used."""
import math
import json
import itertools
import collections
from pathlib import Path

CUTOFF = 7**15 - 1
T = (2**28 * CUTOFF)**2

def floorroot(z,n):
    lo, hi = 0, 1 << ((z.bit_length()+n-1)//n)
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**n<=z: lo=mid
        else: hi=mid
    return lo

def canon(M):
    # No correctness claim depends on a canonical ordering or perfect
    # isomorphism detection. Lean checks each edge's permutation.
    r=len(M)
    neighbours=[[(j,t)for j,t in enumerate(row) if t]for row in M]
    comp=[None]*r
    sizes=collections.Counter(M)
    for i in range(r):
        if comp[i] is not None:continue
        comp[i]=i
        nxt=[i]
        while nxt:
            for j,t in neighbours[nxt.pop()]:
                if comp[j] is None:
                    comp[j]=i
                    nxt.append(j)
    colour=[0]*r
    for _ in range(r+1):
        signatures=[(colour[i],tuple(sorted((colour[j],t)for j,t in neighbours[i])))for i in range(r)]
        names={sig:k for k,sig in enumerate(sorted(set(signatures)))}
        nxt=[names[sig]for sig in signatures]
        if nxt==colour:break
        colour=nxt
    desc={k:tuple(sorted(colour[i]for i,c in enumerate(comp) if c==k))for k in set(comp)}
    first={v:i for i,v in enumerate(M)}
    p=sorted(range(r),key=lambda i:(-sizes[M[i]],desc[comp[i]],comp[i],colour[i],first[M[i]]))
    ordered=tuple(tuple(M[i][j]for j in p) for i in p)
    inv=sum(p.index(i)<<(5*i) for i in range(r))
    return ordered, inv

def pack(v):
    assert all(-2**63<=t<2**63 for t in v)
    return sum((t+2**63)<<(64*i) for i,t in enumerate(v))

def dot(x,y): return sum(a*b for a,b in zip(x,y))

def algebra(M):
    # D = det(A), K = adjugate(A), with A the current prefix.
    D=1
    K=[]
    lines=[]
    W=1
    for i,row in enumerate(M):
        x=[1+4*t for t in row[:i]]
        v=[dot(k,x)for k in K]
        e=D*29-dot(x,v)
        assert e>0
        g=math.gcd(*v,D)
        u=[-z//g for z in v]+[D//g]
        p=e//g
        cost=p*u[i]
        W=math.lcm(W,cost)
        lines.append((u,sum(u),p,cost,i>0 and row==M[i-1]))
        K=[[(e*K[s][t]+v[s]*v[t])//D for t in range(i)]+[-v[s]]for s in range(i)]+[[-z for z in v]+[D]]
        D=e
    r=len(M)
    Z=floorroot(T*W**(29-r)//D,29-r)
    lines=[(u,s,p,W//c,b)for u,s,p,c,b in lines]
    return D,W,Z,lines,K

def solve(M):
    D,W,Z,lines,K=algebra(M)
    r=len(M)
    calls=0
    leaves=0
    survivors=[]
    violations=collections.Counter()
    ksum=list(map(sum,K))
    def visit(i, profile, R, prev):
        nonlocal calls,leaves
        calls+=1
        u,s,p,c,same=lines[i]
        z=s+4*sum(t*u[j] for j,t in profile)
        m=4*u[i]
        for t in range(-7,(prev if same else 6)+1):
            rem=R-c*(z+m*t)**2
            if rem<=0: continue
            new=[(i,t)]+profile if t else profile
            if i+1<r:
                visit(i+1,new,rem,t)
                continue
            leaves+=1
            E=rem+Z
            if r==28:
                d=D*E//W
                assert d*W==D*E
                if math.isqrt(d)**2!=d:continue
            else:
                mask=0
                for j,row in enumerate(K):
                    y=ksum[j]+4*sum(t*row[k]for k,t in new)
                    if D*row[j]*E+W*y*y>W*D*D:mask|=1<<j
                if mask:
                    violations[mask]+=1
                    continue
            a=dict(new)
            prog=tuple(a.get(j,0) for j in range(r))
            child=tuple(row+(prog[j],)for j,row in enumerate(M))+(prog+(0,),)
            mat,perm=canon(child)
            survivors.append((new,perm,mat))
    visit(0,[],29*W-Z,6)
    probes=[]
    while violations:
        _,j=max((sum(freq for m,freq in violations.items() if (m>>j)&1),j)for j in range(r))
        g=math.gcd(D,*K[j])
        u=[v//g for v in K[j]]
        probes.append((j,pack(u),sum(u),D//g))
        violations={m:f for m,f in violations.items() if not (m>>j)&1}
    page=(D,W,Z,[(pack(u),s,p,c,b)for u,s,p,c,b in lines],probes)
    return page,survivors,calls,leaves

def target(geom):
    return [[(j,t)for j,t in enumerate(row)if t] for row in geom]

def run(folder):
    folder.mkdir(exist_ok=True)
    matrices=[((0,),)]
    for r in range(1,29):
        children={}
        counts=collections.Counter()
        records=[]
        weights=[]
        for j,M in enumerate(matrices):
            page,edges,calls,leaves=solve(M)
            edges=[(v,ip,children.setdefault(g,len(children))) for v,ip,g in edges]
            records.append(dict(g=target(M),page=page,es=edges,calls=calls,leaves=leaves))
            counts.update(calls=calls,leaves=leaves,edges=len(edges),probes=len(page[-1]))
            weights.append((calls,j))
        print(r,len(matrices),counts,'largest',max(weights),'children',len(children),flush=True)
        (folder/f's{r}.json').write_text(json.dumps(records,separators=(',',':')))
        matrices=list(children)
    (folder/'s29.json').write_text(json.dumps([dict(g=target(m))for m in matrices],separators=(',',':')))

if __name__=='__main__':
    import sys
    run(Path(sys.argv[1]))
