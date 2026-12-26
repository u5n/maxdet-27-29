"""Integer proposals for the 28-row, short odd vector test.

prepare(g,D) returns a function (e,word) -> hint. Use 0 to keep a row.
The header stores p,t_p,q,t_q,r,t_r in little endian 32-bit lanes.
Then 1, 2 or 4 leaves of 1360 bits, in (++),(-+),(+-),(--) order.
Each leaf consists of 27 signed coefficients (40-bit offset binary),
27 signed quotients (8-bit offset binary), the new coefficient (40-bit
unsigned), and the short even multiplier (24-bit offset binary).

Only proposals are generated here. No factorization, modular square root
or Python arithmetic is trusted by the Lean proofs.
"""
import math,itertools,sys
from pathlib import Path
from functools import lru_cache

def pack(seq,bits):
    return sum(x<<(bits*i) for i,x in enumerate(seq))

def noroot(a,p):
    if pow(a,(p-1)//2,p)!=1:return None
    if p%4==3:return pow(a,(p+1)//4,p)
    k=p-1;r=0
    while k%2==0:k//=2;r+=1
    b=2
    while pow(b,(p-1)//2,p)!=p-1:b+=1
    x=pow(a,(k+1)//2,p)
    y=pow(a,k,p); z=pow(b,k,p)
    while y!=1:
        j=1;w=y*y%p
        while w!=1:j+=1;w=w*w%p
        v=pow(z,1<<(r-j-1),p)
        r=j;x=x*v%p;z=v*v%p;y=y*z%p
    return x

@lru_cache(None)
def primes(k):
    s=bytearray([1])*(2**k+1)
    for p in range(2,2**(k//2)+1):
        if s[p]:s[p*p::p]=bytes((2**k-p*p)//p+1)
    return [i for i in range(3,len(s),2)if s[i]]

def possible(E,D):
    if E<3 or E>=2**44:return
    while E%2==0:E//=2
    for p in primes((E.bit_length()+1)//2):
        if p*p>E:break
        if E%p:continue
        E//=p
        if E%p and p!=7 and D%p:yield p
        while E%p==0:E//=p
    if 1<E<2**32 and E!=7 and D%E:yield E

def matrix(g):return tuple(tuple(dict(c).get(j,0) for j in range(27))for c in g)

def prepare(g,D,cap=1024,maxleaves=4):
    s=tuple(tuple((i,x)for i,x in c)for c in g)
    h=len(set(s))
    if h>10 or any(sum(abs(x)for _,x in c)>31 for c in s):return lambda e,w:0
    N=2**27*7**((26-h)//2)
    if 'gen' in sys.modules:gen=sys.modules['gen']
    else:
        sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'generators'/'upper'))
        import gen
    D0,_,_,_,K=gen.algebra(matrix(s))
    assert D0==D
    const=list(map(sum,K))
    old=[(i,j,x)for i,c in enumerate(s)for j,x in c if i<j]
    @lru_cache(None)
    def signature(E):
        P=sorted(possible(E,D),reverse=True)
        candidates=[]
        for num in range(1,4):
            if len(P)<num or (1<<(num-1))>maxleaves:break
            ps=(P+[1,1])[:num]+[1]*(3-num)
            m=math.prod(ps)
            if m>=2**38 or 4*E>=29*m*m:continue
            roots=[]
            for p in ps:
                if p==1:roots.append(0);continue
                z=noroot((-D*N*N)%p,p)
                if z is None:return candidates
                roots.append(z)
            loc=[(m//p)*pow(m//p,-1,p)*t for p,t in zip(ps,roots)]
            crt=[]
            for j in range(1<<(num-1)):
                t=(loc[0]+(-1 if j&1 else 1)*loc[1]+(-1 if j&2 else 1)*loc[2])%m
                crt.append(2*pow(t,-1,m)%m)
            head=pack([x for pair in zip(ps,roots)for x in pair],32)
            candidates.append((m,crt,head))
        return candidates
    def trial(e,w):
        if e%(N*N):return 0
        E=e//(N*N)
        opt=signature(E)
        if not opt:return 0
        z=[((w>>(4*(26-i)))&15)-7 for i in range(27)]
        extra=[(i,t)for i,t in enumerate(z)if t]
        edges=old+[(27,i,x)for i,x in extra]
        a=[-x-4*sum(row[i]*t for i,t in extra)for x,row in zip(const,K)]+[D]
        assert e==29*D+sum(a[:-1])+4*sum(a[i]*t for i,t in extra)
        def leaf(m,t):
            vec=[t*x%m for x in a]
            u=sorted(set(vec))
            weights=[vec.count(x)for x in u]
            ii=[u.index(v)for v in vec]
            l=m//2
            for k in range(1,min(cap,math.isqrt((29*m*m-1)//(4*E)))+1):
                b0=[(x*k+l)%m-l for x in u]
                v=sum(n*x*x for n,x in zip(weights,b0))
                if 28*v>58*m*m:continue
                b=[b0[i]for i in ii];S=sum(b)
                y=[28*x+S for x in b]
                for i,j,x in edges:
                    y[i]+=4*x*b[j]
                    y[j]+=4*x*b[i]
                norm=sum(x*t for x,t in zip(b,y))
                if S%2==0:
                    i=max(range(28),key=lambda i:abs(y[i]))
                    if norm+4*k*k*E>=2*m*abs(y[i]):continue
                    b[i]+=m if y[i]<0 else -m
                elif norm+4*k*k*E>=29*m*m:continue
                c=2*k
                if b[27]<0:b=[-x for x in b];c=-c
                S=sum(b)
                y=[28*x+S for x in b]
                for i,j,x in edges:
                    y[i]+=4*x*b[j]
                    y[j]+=4*x*b[i]
                assert all(z%m==0 for z in y)
                assert S%2 and sum(x*t for x,t in zip(b,y))+c*c*E<29*m*m
                return (pack((x+2**39 for x in b[:-1]),40)+
                    (pack((z//m+128 for z in y[:-1]),8)<<1080)+
                    (b[27]<<1296)+((c+2**23)<<1336))
            return 0
        for m,crt,head in opt:
            result=head
            for i,t in enumerate(crt):
                code=leaf(m,t)
                if not code:break
                result+=code<<(192+1360*i)
            else:return result
        return 0
    return trial
