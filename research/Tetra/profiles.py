"""Complete the zero ordinary-block case and classify normalized shifted Grams.

An independently checked determinant here uses the full 29 by 29 matrix.
The C++ sweep treats the nonzero ordinary-block case. See README.md.
"""
from collections import Counter
from itertools import product, permutations
from math import gcd
import re

N = 29
SCALE = (2**28*7**13)**2
TARGET = SCALE * 45**2


def fee(v):
    return (v*v-1)//8


def det(A):
    """Bareiss determinant, with divisibility tested at every elimination."""
    A = [list(row) for row in A]
    n = len(A)
    last = sign = 1
    for k in range(n-1):
        if A[k][k] == 0:
            i = next((i for i in range(k+1,n) if A[i][k]), None)
            if i is None:
                return 0
            A[i],A[k] = A[k],A[i]
            sign = -sign
        p = A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j],r = divmod(p*A[i][j] - A[i][k]*A[k][j],last)
                assert r == 0
        last = p
    return sign*A[-1][-1]


def gram(M):
    return [[t + (28 if i==j else 0) for j,t in enumerate(v)]
            for i,v in enumerate(M)]


def flat():
    """All ordinary rows form one panel. The anchor itself is reserved."""
    values = range(-19,22,4)
    for d in (1,2):
        g = N-d
        zero = (-3,)*d
        pool = [p for p in product(values,repeat=d)
                if d <= sum(map(fee,p)) <= 65-(g-1)*d and p != zero]

        def run(chosen,options,cost):
            if cost>65:
                return
            pad = g-len(chosen)
            assert pad >= 1
            rows = chosen + [zero]*pad
            # 28I + J has determinant 28^(g-1)(28+g) and inverse
            # ((28+g)I - J) / D.
            R = [sum(r[i] for r in rows) for i in range(d)]
            D = 28*(28+g)
            def adjust(i,j):
                return (28+g)*sum(r[i]*r[j] for r in rows) - R[i]*R[j]
            s = 29*D-adjust(0,0)
            for h in ([1] if d==1 else values):
                if fee(h)+cost > 65:
                    continue
                a = s if d==1 else s*(29*D-adjust(1,1))-(h*D-adjust(0,1))**2
                B,rem = divmod(a*28**(g-1)*(28+g),D**d)
                assert rem == 0
                if B not in {SCALE*k*k for k in range(45,60)}:
                    continue
                M = [tuple([1]*g+list(r)) for r in rows]
                M += [tuple([r[i] for r in rows]+[1 if i==j else h for j in range(d)])
                      for i in range(d)]
                assert B==det(gram(M))
                yield M
            if pad == 1:
                return
            for i,p in enumerate(options):
                tail = options[i:]
                if d==2:
                    tail = [q for q in tail if (q[0]+3)*(p[1]+3)==(q[1]+3)*(p[0]+3)]
                yield from run(chosen+[p],tail,cost+sum(map(fee,p))-d)
        yield from run([],pool,d*g)


def recovered(lines):
    """Expand each reported nonzero-block profile and audit its determinant."""
    for line in lines:
        assert line.startswith('HIT q=')
        k,t = divmod(int(line.split()[1].split('=')[1]),7)
        assert t==0 and 45<=k<=59
        c,m = map(int,re.findall(r'[cm]=(-?\d+)',line))
        samples = [(int(n),tuple(map(int,t.split(','))))
                   for n,t in re.findall(r'(\d+):\[([\d,-]+)\]',line)]
        rows = [v for n,v in samples for _ in range(n)]
        assert len(rows)==N
        def value(v,w):
            r,x,y,z = v
            R,X,Y,Z = w
            a = x*Y+y*X+2*m*z*Z
            assert a%c == 0
            return r*R+4*(a//c)
        M = [tuple(value(v,w) for w in rows) for v in rows]
        assert all(row[i]==1 for i,row in enumerate(M))
        assert det(gram(M)) == SCALE*k*k
        yield M


def canonical(M):
    """Sort equal-row classes by size, then minimize over all remaining ties."""
    classes = list(Counter(M))
    W = sorted([(M.count(v),M.index(v)) for v in classes],reverse=True)
    cells = []
    for k,i in W:
        if cells and cells[-1][0]==k:
            cells[-1][1].append(i)
        else:
            cells.append((k,[i]))
    def order(seq):
        ix = [i for group in seq for i in group]
        return tuple(tuple(M[i][j] for j in ix) for i in ix)
    return tuple(k for k,_ in W),min(order(seq) for seq in
                                    product(*(permutations(G) for _,G in cells)))


def full(W,A):
    idx = [i for i,w in enumerate(W) for _ in range(w)]
    return [tuple(A[i][j] for j in idx) for i in idx]


def rank(M):
    """Fraction-free row elimination over Q."""
    Q = []
    for r in M:
        for j,u in Q:
            if r[j]:
                r = [v*u[j]-r[j]*w for v,w in zip(r,u)]
        k = next((i for i,v in enumerate(r) if v),None)
        if k is not None:
            g = gcd(*r)
            Q.append((k,[v//g for v in r]))
    return len(Q)


def family(lines):
    x = Counter(canonical(M) for M in flat())
    y = Counter(canonical(M) for M in recovered(lines))
    all_types = sorted(set(x)|set(y))
    volumes = {p:det(gram(full(*p))) for p in all_types}
    data = sorted(all_types,key=volumes.get)
    print('All-ordinary-panel branch',sum(x.values()),'solutions')
    print('Nonzero ordinary block',sum(y.values()),'solutions')
    print('Combined',len(data),'types')
    print('id k flat nonflat price rank multiplicities lower_triangle')
    for i,k in enumerate(data):
        W,A = k
        M = full(*k)
        assert len(M)==N and all(w>0 for w in W)
        j = next(t for t in range(45,60) if volumes[k]==SCALE*t*t)
        e = sum(sum(map(fee,r)) for r in M)//2
        print(i,j,x[k],y[k],e,rank(M),W,tuple(A[u][v] for u in range(len(A)) for v in range(u)))
    assert (sum(x.values()),sum(y.values()),len(data))==(5,307,67)
    assert [sum(v==SCALE*j*j for v in volumes.values()) for j in range(45,52)]==[29,15,10,7,2,2,2]
    return data


def power(W,A):
    """Reduced matrices of powers of the expanded matrix and their traces."""
    P = A
    powers = []
    for _ in range(5):
        powers.append(P)
        P = [[sum(u*w*v for u,w,v in zip(x,W,y)) for y in A] for x in P]
    return powers,tuple(sum(w*p[i][i] for i,w in enumerate(W)) for p in powers)


def form(F,v):
    return sum(u*x*y for x,r in zip(v,F) for y,u in zip(v,r))


def shells(W,powers):
    R = {}
    for v in product(*(range(-w,w+1,2) for w in W)):
        if (sum(v)-N)%4:
            continue
        key = tuple(form(F,v) for F in powers[:4])
        R.setdefault(key,[]).append(v)
    return R


def pairs(data):
    moments = [power(*p) for p in data]
    volumes = [det(gram(full(*p))) for p in data]
    table = {}
    for i,(W,A) in enumerate(data):
        P,T = moments[i]
        R = shells(W,P)
        for j,(V,B) in enumerate(data):
            Q,U = moments[j]
            if T!=U or volumes[i]!=volumes[j]:
                continue
            allowed = [R.get(tuple(28*Q[k][t][t]+Q[k+1][t][t] for k in range(4)),[])
                       for t in range(len(V))]
            if all(allowed):
                table[i,j] = allowed
    matched = {(i,j) for i,j in table if (j,i) in table}
    print('All tested pairs',len(data)**2,'one-way survivors',len(table))
    print('Two-way survivors and column sums within row classes')
    for i,j in sorted(matched):
        print(i,j,table[i,j])
    assert matched=={(10,24),(21,24),(24,10),(24,21)}
