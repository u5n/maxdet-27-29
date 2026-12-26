"""Proposal generator for Branch on the canonical 27-point word.

branch(g) takes a list of 27 sparse columns in the same format as
Upper29.Raw. render(a) produces a term of type Global29.Branch.
allow(a, word) returns True when the word is retained. Every used
relation, mask, and bound is rechecked by the Lean kernel.
"""
import itertools
import math
from functools import lru_cache
import rankgen

ZERO=(0,0,0,0,[])
MINUS=0x777777777777777777777777777
ONES=0x111111111111111111111111111

def kernel(g):
    n=len(g)
    M=[[1]*n]
    for c in g:
        row=[0]*n
        for i,v in c:row[i]+=v
        M.append(row)
    k=0
    pivots=[]
    for j in range(n):
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None:continue
        M[i],M[k]=M[k],M[i]
        row=M[k]
        pivots.append(j)
        for i in range(k+1,len(M)):
            if not M[i][j]:continue
            vals=[row[j]*a-M[i][j]*b for a,b in zip(M[i],row)]
            d=math.gcd(*vals)
            M[i]=vals if d<=1 else [x//d for x in vals]
        k+=1
    if k==n:return k-1,0
    # An arbitrary deterministic combination usually catches every
    # word of interest not perpendicular to the null space.
    u=[pow(159031,i+1,16777213)-8325521 for i in range(n)]
    for j,row in reversed(list(zip(pivots,M))):
        u[j]=0
        a=sum(x*y for x,y in zip(row,u))
        d=math.gcd(a,row[j])
        u=[v*(row[j]//d) for v in u]
        u[j]=-a//d
    v=math.gcd(*u)
    if v>1:u=[x//v for x in u]
    assert sum(u)==0 and all(not sum(u[i]*t for i,t in c) for c in g)
    if any(not -2**63<=x<2**63 for x in u):return k-1,0
    return k-1,sum((x+2**63)<<(64*i)for i,x in enumerate(u))

def choices(g,k,limit):
    classes={}
    for i,c in enumerate(g):
        col=tuple((j,t)for j,t in c)
        classes.setdefault(col,[]).append(i)
    groups=sorted((v for v in classes.values() if len(v)>1),key=len,reverse=True)
    # Every subset of repeated classes is eligible. Singleton classes
    # cannot increase the score used for the lower width cutoff.
    options=[]
    for t in range(1,len(groups)+1):
        least=next((f for f in range(2,27) if 28*(2*f-2*t+k+3-29)-f*f>=-1),None)
        if least is None or sum(map(len,groups[:t]))<least:continue
        for block in itertools.combinations(groups,t):
            size=sum(map(len,block))
            if not least<=size<27:continue
            mask=sum(1<<(4*(26-i))for group in block for i in group)
            options.append((least-size,-size,mask,least))
    keep=[]
    for _,_,m,n in sorted(options):
        if any(n-(m&~a).bit_count()>=b for a,b in keep):continue
        keep.append((m,n))
        if len(keep)>=limit:break
    return keep

def branch(g,limit=6):
    assert len(g)==27
    point=next((i for i,c in enumerate(g)if not c),None)
    if point is None or not limit:return ZERO
    k,vector=kernel(g)
    if not vector:return ZERO
    while k>=0:
        fences=choices(g,k,limit)
        if not fences:return ZERO
        bits=rankgen.witnesses(g,k)
        if bits is not None:
            return (point,k,bits,vector,fences)
        k-=1
    return ZERO

def render(a):
    i,k,b,v,fs=a
    fences='['+','.join(f'⟨{hex(m)},{n}⟩'for m,n in fs)+']'
    return f'⟨{i},{k},{hex(b)},{hex(v)},{fences}⟩'

@lru_cache(maxsize=256)
def coeffs(x):
    return tuple(((x>>(64*(26-i)))%(1<<64))-(1<<63) for i in range(27))

def allow(a,word):
    fs=a[4]
    if not fs:return True
    v=word^MINUS
    w=v|(v>>1)
    flags=(w|(w>>2))^ONES
    if all((flags&m).bit_count()<n for m,n in fs):return True
    return not sum(x*((word>>(4*i))&15) for i,x in enumerate(coeffs(a[3])))
