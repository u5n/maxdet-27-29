"""Optional discovery of a separating certificate (not part of verification).

Run `python Global29/colsearch.py 6680` to compare a new LP search with
the archived certificate.  Use --output to save the alternative witness
in a fresh gzip file.  The sparse Gram source is the first field of the
archive. The Lean API checks its identity against Cover.Fit27 separately.
Different LP implementations may give different integer cuts. Replaying
the fixed witness in colgen.py does not use an LP implementation.
"""
import argparse
import gzip
import itertools
import json
import math
import os
from pathlib import Path
import sys
import warnings

os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog,OptimizeWarning
from sympy import factorint
import colgen
sys.path.insert(0,str(colgen.HERE.parent/'generators'/'upper'))
import gen
gen.CUTOFF=320*7**12
gen.T=(2**28*gen.CUTOFF)**2
warnings.filterwarnings('ignore',message='Unrecognized options.*',category=OptimizeWarning)

def rowset(g):
    classes={}
    for j,x in enumerate(g):
        classes.setdefault(tuple(sorted(tuple(t)for t in x)),[]).append(j)
    return list(classes.values())

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def geometry(g):
    M=tuple(tuple(dict(c).get(x,0)for x in range(27))for c in g)
    D,W,Z,rl,K=gen.algebra(M)
    classes=rowset(g)
    sizes=list(map(len,classes))
    refs=[c[0]for c in classes]
    H=[[1+4*M[i][j]for j in refs]for i in refs]
    B=[[(D if i==j else 0)-28*K[i][j]for j in refs]for i in refs]
    h=math.gcd(D,*sum(B,[]))
    return D,W,Z,rl,H,sizes,[[x//h for x in row]for row in B],D//h

def model(g):
    D,W,Z,rl,H,sizes,B,q=geometry(g)
    p=math.prod(int(z)for z,n in factorint(D).items()if n%2)
    pivot=sizes.index(1)
    words=[range(-s,s+1,2)for s in sizes]
    words[pivot]=(1,)
    n=len(sizes)
    A=[]
    for s in itertools.product(*words):
        d=q+dot(s,[dot(v,s)for v in B])
        if d>=0:A.append((s,d))
    A.sort(key=lambda t:t[1])
    ls=[]
    for s,a in A:
        u=[dot(v,s)for v in B]
        partners=set()
        for k,(t,b)in enumerate(A):
            r=(dot(t,u)-q*(27+sum(s)-sum(t)))%(4*q)
            lim=math.isqrt(a*b)
            for z in itertools.chain(range(r,lim+1,4*q),range(4*q-r,lim+1,4*q)):
                e=p*(a*b-z*z)
                if math.isqrt(e)**2==e:
                    partners.add(k)
                    break
        ls.append(partners)
    S=np.array([s for s,_ in A],np.int64)
    ix,iy=np.tril_indices(n)
    T=np.array([29]+[sizes[i]*sizes[j]*H[i][j]+28*sizes[i]*(i==j)for i,j in zip(ix,iy)])
    V=np.column_stack([np.ones(len(A),int),S[:,ix]*S[:,iy]])
    return sizes,B,q,p,A,ls,T,V

def ray(T,V,force,weighted=False):
    sel=list(force)
    n=len(T)
    m=len(V)
    if not weighted:
        lp=linprog(np.zeros(n),A_ub=-V[sel,:] if sel else None,
            b_ub=np.zeros(len(sel)) if sel else None,A_eq=T[None,:],b_eq=[-1],
            bounds=(None,None),method='highs',options={'threads':1})
    else:
        obj=np.ones(m)
        obj[sel]=0
        cols=sp.hstack([-sp.csc_matrix(V),-sp.eye(m)])
        lp=linprog(np.concatenate([np.zeros(n),obj]),A_ub=cols,b_ub=np.zeros(m),
            A_eq=np.concatenate([T,np.zeros(m)])[None,:],b_eq=[-1],
            bounds=[(None,None)]*n+[(0,0)if not u else (0,None)for u in obj],
            method='highs',options={'threads':1})
    if not lp.success:return None
    a=lp.x[:n]
    return a,np.nonzero(V@a < -1e-6)[0]

def spread(T,V,forced,maxround=5):
    hard=set(forced)
    best=None
    for _ in range(maxround):
        result=ray(T,V,sorted(hard),weighted=True)
        if result is None:break
        a,xs=result
        best=a,set(xs)
        if len(xs)<2:break
        hard.update(set(range(len(V)))-best[1])
        idx=np.array(sorted(best[1]))
        values=V[idx]@a
        hard.update(idx[np.argsort(-values)[:max(1,len(idx)//5)]])
    if best is None:raise ValueError('no separation')
    return best

def integer(w,T,V,hard):
    keep=V@w>=-1e-6
    assert all(keep[k]for k in hard)
    for d in range(4,13):
        u=np.rint(w*10**d).astype(np.int64)
        if int(np.abs(u).max()) * len(u) * 1024 >= 2**62:
            raise ValueError('increase integer search precision')
        u[0]+=max(0,-(V[keep]@u).min(initial=0))
        if T@u<0:
            u=u//math.gcd(*map(int,u))
            return list(map(int,u)),set(np.nonzero(V@u<0)[0])
    raise ValueError('ill-conditioned LP witness')

def make(g):
    sizes,B,q,sf,A,ls,T,V=model(g)
    pivot=sizes.index(1)
    n=len(sizes)
    assert n<=8
    order=[pivot]+[j for j in range(n)if j!=pivot]
    inv={j:k for k,j in enumerate(order)}
    lower=list(zip(*np.tril_indices(n)))
    def weight(u):
        return [u[0],[(inv[i],inv[j],c)for (i,j),c in zip(lower,u[1:])if c]]
    alive=set(range(len(A)))
    waves=[]
    for _ in range(5):
        feasible={j for j in sorted(alive)if ray(T-V[j],V,ls[j]&alive)is None}
        if alive==feasible:raise ValueError('no separation')
        waves.append(alive-feasible)
        if ray(T,V,feasible)is not None:break
        alive=feasible
    w,_=spread(T,V,feasible)
    u,asked=integer(w,T,V,feasible)
    root=weight(u)
    batches=[]
    later=feasible.copy()
    for xs in reversed(waves):
        later|=xs
        batch=[]
        for j in sorted(xs&asked):
            ids=sorted(ls[j])
            vs=V[np.array(ids,dtype=np.int64)]
            hard=[k for k,t in enumerate(ids)if t in later]
            w,_=spread(T-V[j],vs,hard,maxround=1)
            u,neg=integer(w,T-V[j],vs,hard)
            asked|={ids[k]for k in neg}
            batch.append(([A[j][0][k]for k in order],weight(u)))
        batches.append(batch)
    steps=sum(reversed(batches),[])
    assert len(asked)==len(steps)
    D,W,Z,rl,*_=geometry(g)
    sq=math.isqrt(D//sf)
    assert sq*sq*sf==D
    lines=[(gen.pack(row),s,d,c,same)for row,s,d,c,same in rl]
    cl=[None]*27
    for t,v in enumerate(rowset(g)):
        for j in v:cl[j]=inv[t]
    beta=[[B[j][k]for k in order]for j in order]
    print('nonnegative classes',len(A),'waves',list(map(len,waves)),
          'steps',len(steps),'q',q,'square class',sf,'sizes',sizes)
    return (g,D,W,lines,cl,[sizes[j]for j in order],beta,q,sf,sq,root,steps)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case',type=int)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    source=colgen.HERE/'coldata'/f'{args.case}.json.gz'
    old=gzip.decompress(source.read_bytes())
    raw=json.dumps(make(json.loads(old)[0]),separators=(',',':')).encode()
    print('matches archived proposal',raw==old)
    if args.output:
        with args.output.open('xb')as stream:
            stream.write(gzip.compress(raw,mtime=0))

if __name__=='__main__':main()
