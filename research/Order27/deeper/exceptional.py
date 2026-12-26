"""Exceptional extension profiles for exactly two deletions."""
from frontier import bareiss,R
from math import prod,isqrt,lcm
from itertools import product

def repairable(G):
    # Deletion of one endpoint must remove the only exceptional pair.
    [(a,b)]=[(i,j) for i in range(27) for j in range(i) if G[i][j] not in (-1,3)]
    for v in (a,b):
        nbr=[sum(1<<j for j in range(27) if j!=v and (j==i or G[i][j]==3)) for i in range(27)]
        if all(nbr[i]==nbr[j] for i in range(27) for j in range(i)
               if i!=v and j!=v and G[i][j]==3):
            return True
    return False

def realize(L,X,Y,over,t,j,theta,eps):
    blocks=[];left=[];right=[]
    for i,(r,x,y,u) in enumerate(zip(L,X,Y,over)):
        blocks.extend([i]*r)
        if j==i:
            x-=theta;y-=eps;r-=1
            left.append(4*theta-1);right.append(4*eps-1)
        assert 0<=u<=min(x,y) and x+y-u<=r
        left.extend([3]*x+[-1]*(r-x))
        right.extend([3]*u+[-1]*(x-u)+[3]*(y-u)+[-1]*(r-x-y+u))
    assert len(left)==len(right)==25
    G=[[27 if i==j else 3 if a==b else -1 for j,b in enumerate(blocks)]+[left[i],right[i]]
       for i,a in enumerate(blocks)]
    G.extend([left+[27,t],right+[t,27]])
    return G

def work(L,h):
    p=lcm(*(6+r for r in L))
    P=prod((6+r)*6**(r-1) for r in L)
    weights=tuple(p//(6+r) for r in L)
    w=sum(r*f for r,f in zip(L,weights))
    d=4*p-w;D=d*(P//p)
    z=24*p*d
    base=d*(672*p-24*w)
    divisor=(4*z)**2
    target=(R**2*divisor+D-1)//D
    if base**2<target:return
    h['cores']+=1
    n=len(L)
    group=tuple(i for i in range(1,n) if L[i]==L[i-1])
    def ordinary(minimum):
        def rec(i,a,b,X):
            if i==n:
                if not any(X) or (sum(x>0 for x in X)==1 and
                        all(not x or x==r for x,r in zip(X,L))):return
                F=base-d*a-6*(4*b+4*p-2*w)**2
                if F>=minimum:
                    yield F,b,X,sum(1<<v for v in group if X[v]<X[v-1])
                return
            r=L[i];f=weights[i]
            for x in range(r+1):
                aa=a+16*f*x*(r-x)
                bb=b+f*x
                if base-d*aa-6*max(0,4*bb+4*p-2*w)**2>=minimum:
                    yield from rec(i+1,aa,bb,X+(x,))
        return sorted(rec(0,0,0,()),reverse=True)
    def special(minimum,j,theta):
        def rec(i,a,b,X):
            if i==n:
                F=base-d*a-6*(4*b+4*p-2*w)**2
                if F>=minimum:yield F,b,X
                return
            if i==j:
                yield from rec(i+1,a,b,X)
                return
            r=L[i];f=weights[i]
            m=X[i-1] if i in group and j!=i-1 else r
            for x in range(m+1):
                aa=a+16*f*x*(r-x)
                bb=b+f*x
                if base-d*aa-6*max(0,4*bb+4*p-2*w)**2>=minimum:
                    yield from rec(i+1,aa,bb,X[:i]+(x,)+X[i+1:])
        r=L[j];f=weights[j]
        for x in range(theta,theta+r):
            a=16*f*x*(r-x)+32*p
            b=f*x
            assert a>=16*p
            if base-d*a-6*max(0,4*b+4*p-2*w)**2>=minimum:
                yield from rec(0,a,b,(0,)*j+(x,)+(0,)*(n-1-j))
    def hits(A,b,X,B,c,Y,special_at=None,theta=0):
        s=sum(f*x*y for f,x,y in zip(weights,X,Y))
        g=(6*w-24*(b+c)-16*s)*d+6*(4*b-w)*(4*c-w)
        tol=isqrt(A*B-target)
        shifts=(-5,7) if theta==0 else (-1,3)
        summand=16*p*d
        for eps in ([0] if not theta else [0,1]):
            if theta and (eps>Y[special_at] or Y[special_at]-eps>=L[special_at]):continue
            need=[]
            for t in shifts:
                lo=-((g+tol-t*z)//summand)-theta*eps
                hi=(t*z-g+tol)//summand-theta*eps
                if hi>=lo:need.append((t,lo,hi))
            if not need:continue
            intervals=[]
            for i,(r,x,y) in enumerate(zip(L,X,Y)):
                if i==special_at:
                    r-=1;x-=theta;y-=eps
                intervals.append(range(max(0,x+y-r),min(x,y)+1))
            lower=sum(v.start for v in intervals)
            upper=sum(v.stop-1 for v in intervals)
            for t,lo,hi in need:
                for ov in range(max(lo,lower),min(hi,upper)+1):
                    q=t*z-g-summand*(ov+theta*eps)
                    A0,r0=divmod(D*(A*B-q*q),divisor)
                    assert not r0 and A0>=R**2
                    h['large']+=1
                    k=isqrt(A0)
                    if k*k!=A0:continue
                    for over in product(*intervals):
                        if sum(over)!=ov:continue
                        G=realize(L,X,Y,over,t,special_at,theta,eps)
                        assert bareiss(G)==A0*4**26
                        if repairable(G):
                            h['shallow']+=1
                            continue
                        h[4*theta-1 if theta else t]+=1
                        yield k,G

    # Exceptional entry between the added vertices.
    top=isqrt(target-1)+1
    prefix=ordinary(top)
    if prefix:
        M=prefix[0][0]
        candidates=ordinary((target+M-1)//M)
        for i,(A,b,X,inv) in enumerate(prefix):
            if inv:continue
            eq=sum(1<<j for j in group if X[j]==X[j-1])
            for j in range(i,len(candidates)):
                B,c,Y,desc=candidates[j]
                if A*B<target:break
                if eq&desc:continue
                h['corner_pairs']+=1
                yield from hits(A,b,X,B,c,Y)
    # Exceptional entry in the first column. Only one exceptional cell.
    upper=base-16*p*d
    if upper*base<target:return
    candidates=ordinary((target+upper-1)//upper)
    if not candidates:return
    M=candidates[0][0]
    for j in range(n):
        if j in group:continue
        for theta in (-1,2):
            for A,b,X in special((target+M-1)//M,j,theta):
                eq=sum(1<<t for t in group if j!=t-1 and X[t]==X[t-1])
                for B,c,Y,desc in candidates:
                    if A*B<target:break
                    if eq&desc:continue
                    h['tail_pairs']+=1
                    yield from hits(A,b,X,B,c,Y,j,theta)
