"""Produce proposals for Global29.Mark.check, with Python integers only.

The input g is a list of sparse columns [[(i,t), ...], ...] in exactly
the same order as the Upper29.Raw object to be checked. The main interface
mark(g) returns a Lean expression or None when no obstruction was found.
"""
from collections import defaultdict
from math import gcd


def grouping(g):
    """The largest available groups at each number of classes."""
    groups=defaultdict(list)
    for i,c in enumerate(g):
        groups[tuple((a,b) for a,b in c)].append(i)
    if () not in groups:
        return None
    point=groups[()][0]
    choices=[]
    mask=0
    f=0
    for t,c in enumerate(sorted(groups.values(),key=len,reverse=True),1):
        for i in c:
            mask|=1<<i
        f+=len(c)
        if f>26:break
        if f>=2:
            base=28*(2*f-2*t+1-29)-f*f
            need=max(0,(-1-base+27)//28)
            choices.append((need,t,mask))
    if not choices:
        return None
    k,_,pick=min(choices)
    return point,pick,k


def witnesses(g,k):
    """Forward elimination. Each recorded row kills all earlier pivots."""
    if k==0:return 0
    active=[i for i,c in enumerate(g) if c]
    n=len(active)
    r=len(g)
    if n<k:return None
    M=[[0]*n+[int(i==j) for j in range(n)] for i in range(n)]
    idx={x:i for i,x in enumerate(active)}
    for j,c in enumerate(active):
        for a,v in g[c]:
            if a in idx:
                M[idx[a]][j]+=v
    t=0
    bits=0
    for j in range(n):
        i=next((h for h in range(t,n) if M[h][j]),None)
        if i is None:continue
        M[i],M[t]=M[t],M[i]
        piv=M[t]
        row=[0]*r
        for a,u in zip(active,piv[n:]):
            if abs(u)>15:return None
            row[a]=u
        code=active[j]+sum((z+16)<<(5+5*a) for a,z in enumerate(row))
        bits|=code<<((5+5*r)*t)
        t+=1
        if t==k:return bits
        for i in range(t,n):
            row=M[i]
            if not row[j]:continue
            z=[piv[j]*a-row[j]*b for a,b in zip(row,piv)]
            d=gcd(*z)
            M[i]=z if d==1 else [x//d for x in z]
    return None


def proposal(g):
    group=grouping(g)
    if group is None:return None
    point,pick,k=group
    bits=witnesses(g,k)
    if bits is None:return None
    return point,pick,k,bits


def mark(g):
    p=proposal(g)
    if p is None:return None
    point,pick,k,bits=p
    return f'⟨{point},{pick},{k},{hex(bits)}⟩'
