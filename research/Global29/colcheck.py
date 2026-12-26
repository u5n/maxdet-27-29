"""Independent integer diagnostic for the compact column witnesses.

The archive stores the same Gram entries as compressed offsets (g-1)/4.
Here the tests use ordinary tuple arithmetic and direct integer square
roots, not the packed lanes, residue tables or iteration of the Lean code.
Only the Lean checks establish the theorem.
"""
from datetime import datetime,timezone
from pathlib import Path
from itertools import product
from math import isqrt,prod
import gzip
import hashlib
import json

def check(source):
    data=source.read_bytes()
    print(source.name,hashlib.sha256(data).hexdigest())
    g,D,W,lines,cl,sizes,B,q,sf,sq,root,steps=json.loads(gzip.decompress(data))
    assert D==sf*sq**2 and min(q,sf,sq)>0 and sizes[0]==1
    labels=range(len(sizes))
    rows=range(27)
    assert [cl.count(i)for i in labels]==sizes
    gram=[[28*(i==j)+1+4*dict(g[j]).get(i,0)for j in rows]for i in rows]
    assert gram==list(map(list,zip(*gram)))
    for i,j in product(rows,rows):
        assert q*gram[i][j]-sum(B[cl[i]][cl[k]]*gram[k][j]for k in rows)==28*q*(i==j)
    H=[[sum(gram[i][j]for i in rows if cl[i]==k for j in rows if cl[j]==l)
        for l in labels]for k in labels]
    def cost(w,x):
        return w[0]+sum(c*x[i]*x[j]for i,j,c in w[1])
    def total(w):
        return 29*w[0]+sum(c*H[i][j]for i,j,c in w[1])
    def cov(x):
        return [sum(x[i]*B[i][j]for i in labels)for j in labels]
    def dot(x,y):
        return sum(u*v for u,v in zip(x,y))
    domain=[[1]]+[range(h,-h-1,-2)for h in sizes[1:]]
    live={x:t for x in product(*domain)if(t:=q+dot(cov(x),x))>=0}
    print('all',prod(map(len,domain)),'nonnegative',len(live))
    visits=allowed=0
    gaps=[]
    for a,w in steps:
        x=tuple(a)
        assert x in live
        t=cost(w,x)-total(w)
        assert t>0
        gaps.append(t)
        u=cov(x)
        for y,d in live.items():
            visits+=1
            m=live[x]*d
            r=dot(u,y)-q*(27+sum(x)-sum(y))
            floor=(-isqrt(m)-r+4*q-1)//(4*q)
            for z in range(r+4*q*floor,isqrt(m)+1,4*q):
                h=sf*(m-z*z)
                if isqrt(h)**2==h:
                    assert cost(w,y)>=0
                    allowed+=1
                    break
        del live[x]
    assert total(root)<0 and all(cost(root,x)>=0 for x in live)
    print('steps',len(steps),'visits',visits,'compatible',allowed,'remaining',len(live))
    print('min cut slack',min(gaps),'final total',total(root),
          'min final cost',min(cost(root,x)for x in live))
    print('root',root)

if __name__=='__main__':
    print(datetime.now(timezone.utc).isoformat())
    for f in sorted((Path(__file__).resolve().parent/'coldata').glob('*.json.gz')):
        check(f)
    print(datetime.now(timezone.utc).isoformat())
