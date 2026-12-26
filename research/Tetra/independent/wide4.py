#!/usr/bin/env python3
"""Independent enumeration for energy <= 65, minimum price <= 2.

The rank of G-28I is at most four. All-ones principal blocks may have
size up to 28. Neither a large-panel determinant theorem nor a unit
edge is assumed. See WIDE.md for the argument.
"""
from collections import Counter,defaultdict
from hashlib import sha256
import re
from argparse import ArgumentParser
from itertools import combinations_with_replacement,permutations,product,chain
from math import gcd
from pathlib import Path
from time import monotonic

HERE=Path(__file__).resolve().parent

LIMIT=65
TARGETS={448*h*h:h for h in range(45,60)}
SF=[m for m in range(-41,42) if not m or all(m%(k*k) for k in range(2,7))]
ZERO=(1,0,0,0)
STEPS=range(-6,7)
NONZERO_HASH='d513768a50efd7051520af8ed2ede6507eb10f99338921136d13646095bf62bf'
ZERO_HASH='8a4463146aeefe0c6f9fbe7eb4f817e876a77b5e74214762cf7e6c609cbe9d45'
IDS=range(29)


def fee(a):
    return (a*a-1)//8


def numerator(v,w,m):
    return v[1]*w[2]+v[2]*w[1]+2*m*v[3]*w[3]


def weight(v,w,c,m):
    h,r=divmod(numerator(v,w,m),c)
    return LIMIT+1 if r else fee(v[0]*w[0]+4*h)


def entry(v,w,c,m):
    h,r=divmod(numerator(v,w,m),c)
    assert r==0
    return v[0]*w[0]+4*h


def pool(c,r,m):
    # Pre-charge the edge between anchors and both contributions to them.
    base=fee(1+4*c)
    for x,y in product(STEPS,repeat=2):
        if fee(r+4*x)+fee(r+4*y)+base>LIMIT:
            continue
        for z in range(-7,8) if m else [0]:
            if x*y+m*z*z==-c*fee(r):
                yield (r,x,y,z)


def grid(c,m):
    # Repetitions allowed, arranged by a single fixed ordering.
    p=(1,c,0,0)
    q=(1,0,c,0)
    ordered=sorted((v for v in pool(c,1,m) if v!=ZERO),
                   key=lambda v:(v[3]==0,v))
    if m and not any(v[3] for v in ordered):
        return
    costs=[[weight(x,y,c,m) for y in ordered] for x in ordered]
    start=fee(1+4*c)
    frontier=[(j,fee(1+4*x)+fee(1+4*y)) for j,(_,x,y,z) in enumerate(ordered)]
    active=[p,q]
    def walk(edge,price):
        if not m or len(active)>2:
            yield active,price
        if len(active)>=28:
            return
        for i,(j,w) in enumerate(edge):
            e=price+w
            if e>LIMIT:
                continue
            u=ordered[j]
            if m and len(active)==2 and u[3]==0:
                break
            active.append(u)
            T=costs[j]
            rest=[(k,b+T[k]) for k,b in edge[i:] if e+b+T[k]<=LIMIT]
            yield from walk(rest,e)
            active.pop()
    yield from walk(frontier,start)


def exceptional(c,m,active,d,base,extras):
    # For m=0 the ordinary vectors all have z=0. Reopen all m for
    # completion, retaining m=0 alone if every z is zero.
    zeros=29-d-len(active)
    for n in ([m] if m else SF):
        avail=[]
        for v in extras[n]:
            e=0
            for x in active:
                e+=weight(x,v,c,n)
                if e+base>LIMIT:
                    break
            else:
                avail.append((v,e))
        for group in combinations_with_replacement(avail,d):
            if not m and n and all(not v[3] for v,_ in group):
                continue
            pair=weight(group[0][0],group[1][0],c,n) if d==2 else 0
            total=base+pair+sum(b for _,b in group)
            if total>LIMIT or any(zeros+b+pair<d for _,b in group):
                continue
            # If the active point has ordinary price one, d=2 still
            # requires at least one additional unit against the exceptions.
            if d==2:
                if any(sum(weight(x,v,c,n) for v in active)<d
                       and sum(weight(x,u,c,n) for u,_ in group)==0 for x in active):
                    continue
            yield n,[v for v,b in group],total


def three(a,b,c,d,e,f,g,h,i):
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)


def reduced(c,m,active,ex):
    # det(28I + D V^t V). Multiply rows 1,2,3 by c to avoid fractions.
    ss=0
    x=y=z=xx=yy=zz=xy=xz=yz=0
    for r,u,v,w in chain(active,ex):
        ss+=r*r
        x+=r*u
        y+=r*v
        z+=r*w
        xx+=u*u
        xy+=u*v
        xz+=u*w
        yy+=v*v
        yz+=v*w
        zz+=w*w
    ss+=29-len(active)-len(ex)
    a,b,f,g=4*y,4*xy+28*c,4*yy,4*yz
    h,i,j,k=4*x,4*xx,4*xy+28*c,4*xz
    l,n,o,p=8*m*z,8*m*xz,8*m*yz,8*m*zz+28*c
    B=((28+ss)*three(b,f,g,i,j,k,n,o,p)-x*three(a,f,g,h,j,k,l,o,p)
         +y*three(a,b,g,h,i,k,l,n,p)-z*three(a,b,f,h,i,j,l,n,o))
    q,r=divmod(B,c**3)
    assert not r
    return q


def nonzero(audit_all=False):
    complete=Counter()
    grids=Counter()
    targets=Counter()
    start=monotonic()
    for c in [-1,1,-2,2,-3,3,-4,4,-5,5]:
        extras={m:list(pool(c,-3,m)) for m in SF}
        for m in SF:
            for active,price in grid(c,m):
                grids[c]+=1
                complete[c,0]+=1
                B=reduced(c,m,active,[])
                if audit_all:
                    crosscheck(c,m,active,[],price,B)
                if B in TARGETS:
                    targets[c,0]+=1
                    yield c,m,price,B,[ZERO]*(29-len(active))+active
                for d in [1,2]:
                    zeros=29-d-len(active)
                    base=price+zeros*d
                    if zeros<=0 or base>LIMIT:
                        continue
                    for n,ex,e in exceptional(c,m,active,d,base,extras):
                        B=reduced(c,n,active,ex)
                        if audit_all:
                            crosscheck(c,n,active,ex,e,B)
                        complete[c,d]+=1
                        if B in TARGETS:
                            targets[c,d]+=1
                            yield c,n,e,B,[ZERO]*zeros+active+ex
        print('c',c,'ordinary',grids[c],'complete',[complete[c,d] for d in range(3)],
              'hits',[targets[c,d] for d in range(3)],'seconds',round(monotonic()-start,3),flush=True)
    assert sum(complete.values())==434906
    print('Total nonzero branch',sum(complete.values()),'hits',sum(targets.values()),flush=True)


def line(v):
    n=gcd(*v)
    if next(i for i in v if i)<0:
        n=-n
    return tuple(i//n for i in v)


def collinear(d):
    # Here w_i consists of the H-entries to the d exceptional points.
    g=29-d
    budget=LIMIT-g*d
    lines=defaultdict(list)
    for v in product(STEPS,repeat=d):
        if not any(v):
            continue
        extra=sum(fee(-3+4*a) for a in v)-d
        if 0<=extra<=budget:
            lines[line(v)].append((v,extra))
    zeros=(0,)*d
    yield [zeros]*g,g*d
    for pool in lines.values():
        active=[]
        def choose(start,left):
            if active:
                yield [zeros]*(g-len(active))+active,LIMIT-left
            if len(active)>=g-1:
                return
            for j in range(start,len(pool)):
                v,t=pool[j]
                if left>=t:
                    active.append(v)
                    yield from choose(j,left-t)
                    active.pop()
        yield from choose(0,budget)


def zeroside(audit_all=False):
    for d in (1,2):
        count=hit=0
        g=29-d
        u=28+g
        for points,cost in collinear(d):
            J=[tuple(-3+4*a for a in row) for row in points]
            sums=[sum(col) for col in zip(*J)]
            sq=[[sum(row[i]*row[j] for row in J) for j in range(d)] for i in range(d)]
            for a in ([0] if d==1 else range(-19,22,4)):
                extra=fee(a) if d==2 else 0
                if cost+extra>LIMIT:
                    continue
                if any(extra+sum(fee(z) for z in col)<d for col in zip(*J)):
                    continue
                count+=1
                M=[[28*u*(29 if i==j else a)-u*sq[i][j]+sums[i]*sums[j]
                    for j in range(d)] for i in range(d)]
                if d==1:
                    B=28*M[0][0]
                else:
                    B,r=divmod(M[0][0]*M[1][1]-M[1][0]**2,28*u)
                    assert not r
                if B not in TARGETS and not audit_all:
                    continue
                A=[(1,)*g+row for row in J]
                for i,col in enumerate(zip(*J)):
                    A.append(col+tuple(1 if i==j else a for j in range(d)))
                if audit_all or B in TARGETS:
                    validate(A,d,cost+extra,B)
                if B in TARGETS:
                    hit+=1
                    yield d,a,cost+extra,B,points,A
        assert count==(281 if d==1 else 177)
        print('zero branch d',d,'complete',count,'hits',hit,flush=True)


def determinant(gram):
    # Integer elimination with exact divisions. The contraction test and
    # the full 29 by 29 test call this with different matrix sizes.
    W=[list(row) for row in gram]
    sign=previous=1
    n=len(W)
    for i in range(n-1):
        if not W[i][i]:
            k=next((k for k in range(i+1,n) if W[k][i]),None)
            if k is None:
                return 0
            W[i],W[k]=W[k],W[i]
            sign=-sign
        pivot=W[i][i]
        for k in range(i+1,n):
            x=W[k][i]
            for j in range(i+1,n):
                W[k][j],remainder=divmod(pivot*W[k][j]-x*W[i][j],previous)
                assert not remainder
        previous=pivot
    return sign*W[-1][-1]


def crosscheck(c,m,active,ex,cost,B):
    # A second calculation of every nonzero-branch determinant. Group
    # only identical profiles and use the quotient matrix with those sizes.
    weights=Counter(active)
    weights.update(ex)
    weights[ZERO]=29-len(active)-len(ex)
    L=list(weights)
    r=range(len(L))
    q=[[entry(u,v,c,m) for v in L] for u in L]
    s=[weights[v] for v in L]
    assert all(q[i][i]==1 for i in r)
    price=[sum(fee(a)*t for a,t in zip(row,s)) for row in q]
    assert sum(x*y for x,y in zip(price,s))==2*cost and min(price)==len(ex)
    M=[[q[i][j]*s[j]+28*(i==j) for j in r] for i in r]
    assert determinant(M)*28**(29-len(L))==B*28**25


def validate(A,d,cost,B):
    assert len(A)==29 and all(len(r)==29 for r in A)
    assert all(A[i][i]==1 for i in IDS)
    assert all(A[i][j]==A[j][i] and A[i][j]%4==1 for i in IDS for j in IDS)
    prices=[sum(map(fee,r)) for r in A]
    assert min(prices)==d and sum(prices)==2*cost and 0<cost<=LIMIT
    G=[[x+28*(i==j) for j,x in enumerate(row)] for i,row in enumerate(A)]
    assert determinant(G)==28**25*B


def canonical(A):
    # Compress equal rows and minimize the matrix over permutations
    # within the tie classes, in descending order of class size.
    counts=Counter(A)
    labels=tuple(sorted(counts.values(),reverse=True))
    classes=[[A.index(x) for x in counts if counts[x]==t] for t in dict.fromkeys(labels)]
    def order(c):
        return tuple(tuple(A[i][j] for j in c) for i in c)
    S=min(order(tuple(chain.from_iterable(p))) for p in product(*map(permutations,classes)))
    return labels,S


def record(c,m,B,rows):
    return f'{c} {m} {B} '+' '.join(str(z) for v in sorted(rows) for z in v)+'\n'


def read_cpp(path):
    # Optional comparison against the raw output of equality.cpp.
    # The independent search above is complete before this file is read.
    result=[]
    for line in path.read_text().splitlines():
        front=re.match(r'HIT q=(\d+) d=(\d+) g=(\d+) h=(\d+) E=(\d+) c=(-?\d+) m=(-?\d+) ',line)
        assert front
        q,d,g,h,e,c,m=map(int,front.groups())
        rows=[]
        for n,data in re.findall(r'(\d+):\[([0-9,-]+)\]',line):
            v=tuple(map(int,data.split(',')))
            assert len(v)==4
            rows.extend([v]*int(n))
        assert len(rows)==29 and d==29-g==sum(v[0]==-3 for v in rows)
        assert g-h==rows.count(ZERO) and q%7==0
        B=448*(q//7)**2
        assert B in TARGETS
        A=[tuple(entry(x,y,c,m) for y in rows) for x in rows]
        assert sum(sum(map(fee,row)) for row in A)==2*e
        result.append(record(c,m,B,rows))
    return sorted(result)


def check_input(types,source):
    text=source.read_text(encoding='utf8')
    pat=r'def g(\d+) : Input := ⟨(\d+),⟨([,0-9]+)⟩,\s*(([⟨⟩,0-9-]+)),\s*\['
    parsed=re.findall(pat,text)
    assert len(parsed)==len(types)
    for i,(k,s,C) in enumerate(types):
        a,b,weights,data,_=parsed[i]
        assert i==int(a)==int(b)
        assert tuple(map(int,weights.split(',')))==s+(0,)*(6-len(s))
        rows=[tuple(map(int,row.split(','))) for row in re.findall(r'⟨([,0-9-]+)⟩',data)]
        assert rows==[r+(0,)*(6-len(s)) for r in C]+[(0,)*6]*(6-len(s))
    print('Recomputed types agree with all',len(parsed),'fixed Lean inputs')


def powers(s,C):
    # For each possible opposite column w, test the moments of
    # the first and second powers using full block sums.
    n=len(s)
    ids=range(n)
    def mul(X,Y):
        return [[sum(X[i][k]*s[k]*Y[k][j] for k in ids) for j in ids] for i in ids]
    A2=mul(C,C)
    A3=mul(A2,C)
    targets={(28*C[j][j]+A2[j][j],28*A2[j][j]+A3[j][j]) for j in ids}
    seen=set()
    for w in product(*(range(-t,t+1,2) for t in s)):
        v=[sum(x*y for x,y in zip(row,w)) for row in C]
        seen.add((sum(x*y for x,y in zip(w,v)),sum(t*x*x for t,x in zip(s,v))))
    trace=sum(A2[j][j]*s[j] for j in ids)
    return trace,targets,seen


def pairs(types):
    rows=[powers(s,C) for _,s,C in types]
    surviving=[(i,j) for i,(a,A,S) in enumerate(rows) for j,(b,B,T) in enumerate(rows)
               if a==b and A<=T and B<=S]
    print('Opposite powers consistent in both directions',surviving)
    assert surviving==[(10,24),(21,24),(24,10),(24,21)]


def verify(args):
    start=monotonic()
    assert 57*28**3 not in TARGETS  # A=J, excluded by the 28-panel cap anyway.
    nonflat,flat=Counter(),Counter()
    text=[]
    zero=[]
    for c,m,e,B,rows in nonzero(args.audit_all):
        d=sum(v[0]==-3 for v in rows)
        A=[tuple(entry(x,y,c,m) for y in rows) for x in rows]
        validate(A,d,e,B)
        nonflat[(TARGETS[B],*canonical(A))]+=1
        text.append(record(c,m,B,rows))
    for d,a,e,B,pts,A in zeroside(args.audit_all):
        flat[(TARGETS[B],*canonical(A))]+=1
        zero.append(record(d,a,B,pts))
    text.sort()
    zero.sort()
    assert len(set(text))==len(text)==307
    assert len(set(zero))==len(zero)==5
    data=''.join(text).encode('ascii')
    print('Nonzero SHA-256',sha256(data).hexdigest())
    zero_digest=sha256(''.join(zero).encode('ascii')).hexdigest()
    print('Zero SHA-256',zero_digest)
    assert sha256(data).hexdigest()==NONZERO_HASH and zero_digest==ZERO_HASH
    if args.export:
        args.export.write_bytes(data)
    if args.cpp:
        assert text==read_cpp(args.cpp)
        print('All 307 sorted nonzero profiles agree with the C++ output')
    classes=sorted(set(nonflat)|set(flat))
    assert not set(nonflat)&set(flat)
    assert len(classes)==67
    frequencies=Counter(k for k,s,C in classes)
    print('Classes by k',sorted(frequencies.items()))
    assert [frequencies[k] for k in range(45,52)]==[29,15,10,7,2,2,2]
    print('id k flat nonflat sizes strict_lower_triangle')
    for i,T in enumerate(classes):
        k,s,C=T
        values=tuple(C[a][b] for a in range(len(s)) for b in range(a))
        print(i,k,flat[T],nonflat[T],s,values)
    check_input(classes,args.lean)
    pairs(classes)
    print('All reported hits passed the full 29 by 29 Bareiss check')
    if args.audit_all:
        print('All terminal determinants also passed the contraction or full Bareiss check')
    print('Elapsed seconds',round(monotonic()-start,3))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument('--audit-all',action='store_true',help='cross-check all intermediate determinants')
    p.add_argument('--export',type=Path,help='export sorted nonzero hit records')
    p.add_argument('--cpp',type=Path,help='compare to the output of equality.cpp')
    p.add_argument('--lean',type=Path,default=HERE.parent/'Finite.lean',
                   help='compare the 67 ordered input matrices with this file')
    verify(p.parse_args())

