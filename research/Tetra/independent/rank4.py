#!/usr/bin/env python3
"""Independent rank-four check for normalized 29 by 29 sign Grams.

Python 3.11 standard library. This is an external exhaustive check over
profiles. No proof assistant is used. See rank4.md for the reductions.
"""
from collections import Counter
from itertools import product,combinations_with_replacement
from math import gcd,isqrt
from pathlib import Path
from hashlib import sha256
from time import monotonic

ZERO=(1,0,0,0)
P=(1,1,0,0)
Q=(1,0,1,0)
LIMIT=56
RAD=range(-6,7)
SF=[m for m in range(-39,40) if m==0 or all(m%(j*j) for j in range(2,7))]
TARGETS={64*(q//7)**2*7:q for q in (322,329,336)}
EXPECTED='bd243da5e50ddd793e1a6aa2fb0c6ce506c5d6a3d4bd5e3e49b2cee954546e0b'


def fee(n):
    assert n%4==1
    return (n*n-1)//8


def cell(u,v,c,m):
    r,x,y,z=u
    R,X,Y,Z=v
    return r*R+4*c*(x*Y+y*X)+8*m*z*Z


def profiles(c,m,r):
    for x,y in product(RAD,repeat=2):
        if fee(r+4*c*x)+fee(r+4*c*y)>LIMIT:
            continue
        for z in RAD if m else [0]:
            v=(r,x,y,z)
            if cell(v,v,c,m)==1:
                yield v


def ray(v):
    a=v[1:]
    n=gcd(*a)
    if next(i for i in a if i)<0:
        n=-n
    return tuple(i//n for i in a)


def gram_dot(v,w):
    return sum(x*y for x,y in zip(v,w))


def triple(a,b,c,d,e,f,g,h,i):
    return a*(e*i-h*f)+b*(f*g-i*d)+c*(d*h-g*e)


def det4(rows,c,m):
    # det(A+28I) = 28^25 det(28I_4 + D * V^t * V).
    r,x,y,z=tuple(zip(*rows))
    M=[]
    for i,(s,k) in enumerate(((r,1),(y,4*c),(x,4*c),(z,8*m))):
        M.append([k*gram_dot(s,t)+(28 if i==j else 0)
                  for j,t in enumerate((r,x,y,z))])
    _,(a,b,c1,d),(e,f,g,h),(i,j,k,l)=M
    return ( M[0][0]*triple(b,c1,d,f,g,h,j,k,l)
            -M[0][1]*triple(a,c1,d,e,g,h,i,k,l)
            +M[0][2]*triple(a,b,d,e,f,h,i,j,l)
            -M[0][3]*triple(a,b,c1,e,f,g,i,j,k))


def det_full(rows,c,m):
    A=[[cell(u,v,c,m)+(28 if i==j else 0) for j,v in enumerate(rows)]
       for i,u in enumerate(rows)]
    prev=1
    sign=1
    for k in range(28):
        if A[k][k]==0:
            i=next((i for i in range(k+1,29) if A[i][k]),None)
            if i is None:
                return 0
            A[k],A[i]=A[i],A[k]
            sign=-sign
        p=A[k][k]
        for i in range(k+1,29):
            for j in range(k+1,29):
                A[i][j],rem=divmod(p*A[i][j]-A[i][k]*A[k][j],prev)
                assert rem==0
        prev=p
    return sign*A[-1][-1]


def minimum_cross(counts,slots,cap):
    # Filling the largest part first maximizes the sum of squared counts.
    total=sum(counts)+slots
    squares=0
    for t in sorted(counts,reverse=True):
        n=min(slots,cap-t)
        slots-=n
        squares+=(t+n)**2
    a,b=divmod(slots,cap)
    return (total*total-squares-a*cap*cap-b*b)//2


def ordinary(c,m,pool,d):
    # Choose all ordinary nonzero vectors first. Ensure p and q appear.
    A=[P,Q]+sorted((v for v in pool if v not in (ZERO,P,Q)),key=lambda v:(v[3]==0,v))
    # Coefficient zero covers all-axis multisets exactly once. Otherwise
    # force a point off the axes by taking the first extra point off-axis.
    F=[i for i,v in enumerate(A) if v[3]]+[i for i,v in enumerate(A) if not v[3]]
    if m and not A[F[0]][3]:
        return
    r=[ray(v) for v in A]
    index={s:i for i,s in enumerate(dict.fromkeys(r))}
    axis=[index[s] for s in r]
    pair=[[fee(cell(u,v,c,m)) for v in A] for u in A]
    assert all((pair[i][j]==0)==(axis[i]==axis[j]) for i in F for j in F)
    g=29-d
    s=g-25
    for t in range(s+1,g):
        k=g-t
        cap=t-s
        if minimum_cross([1,1],t-2,cap)+k*d+pair[0][1]-1>LIMIT:
            continue
        chosen=[0,1]
        counts=[0]*len(index)
        counts[0]=counts[1]=1
        def walk(start,left,cost,cross):
            if left==0:
                yield k,[A[j] for j in chosen],cost
                return
            for at in range(start,len(F)):
                i=F[at]
                if m and left==t-2 and A[i][3]==0:
                    break
                a=axis[i]
                if counts[a]>=cap:
                    continue
                pay=sum(pair[i][j] for j in chosen)
                if pay+cost>LIMIT:
                    continue
                extra=len(chosen)-counts[a]
                counts[a]+=1
                low=minimum_cross(counts,left-1,cap)
                if cost+pay+(low-cross-extra)<=LIMIT:
                    chosen.append(i)
                    yield from walk(at,left-1,cost+pay,cross+extra)
                    chosen.pop()
                counts[a]-=1
        yield from walk(0,t-2, k*d+pair[0][1],1)


def extend(c,m,k,active,d,base,extras):
    if d==0:
        yield m,(),base
        return
    for n in (m,) if m else SF:
        ws=[]
        for u in extras[n]:
            # The k copies of ZERO were already included in base.
            w=0
            for t in active:
                w+=fee(cell(u,t,c,n))
                if w+base>LIMIT:
                    break
            else:
                ws.append((u,w))
        for combo in combinations_with_replacement(ws,d):
            if not m and n and all(u[3]==0 for u,w in combo):
                continue
            extra=fee(cell(combo[0][0],combo[1][0],c,n)) if d==2 else 0
            if any(k+w+extra<d for u,w in combo):
                continue
            total=base+extra+sum(w for u,w in combo)
            if total<=LIMIT:
                yield n,tuple(u for u,w in combo),total


def inspect(rows,c,m,d,energy):
    assert len(rows)==29 and ZERO in rows and P in rows and Q in rows
    assert all(cell(v,v,c,m)==1 for v in rows)
    assert (m==0)==all(v[3]==0 for v in rows)
    fees=[[fee(cell(u,v,c,m)) for v in rows] for u in rows]
    assert sum(map(sum,fees))==energy*2<=LIMIT*2 and min(map(sum,fees))==d
    for i,v in enumerate(rows):
        if v[0]==1 and v!=ZERO:
            assert sum(u[0]==1 and fees[i][j]==0 for j,u in enumerate(rows))<=25
    return det_full(rows,c,m)


def verify(full=False,export=None):
    start=monotonic()
    ordinary_counts=Counter()
    complete_counts=Counter()
    zero_counts=Counter()
    dets=Counter()
    transcript=[]
    squares=Counter()
    hits=[]
    checks=0
    for c in (-1,1):
        extras={m:list(profiles(c,m,-3)) for m in SF}
        for m in SF:
            pool=list(profiles(c,m,1))
            if m and not any(v[3] for v in pool):
                continue
            for d in range(3):
                for k,active,base in ordinary(c,m,pool,d):
                    ordinary_counts[c,d]+=1
                    for n,ex,total in extend(c,m,k,active,d,base,extras):
                        rows=[ZERO]*k+active+list(ex)
                        B=det4(rows,c,n)
                        if full or B in TARGETS or complete_counts[c,d]%353==0:
                            assert inspect(rows,c,n,d,total)==28**25*B
                            checks+=1
                        complete_counts[c,d]+=1
                        zero_counts[c,d]+=int(n==0)
                        dets[B]+=1
                        transcript.append(f'{c} {n} {B} ' + ' '.join(str(z) for v in sorted(rows) for z in v) + '\n')
                        if B>=0 and 448*isqrt(B//448)**2==B:
                            mult=Counter(tuple(cell(u,v,c,n) for v in rows) for u in rows)
                            squares[isqrt(B//448),len(mult),max(mult.values())]+=1
                        if B in TARGETS:
                            hits.append((TARGETS[B],d,c,n,total,sorted(Counter(rows).items())))
    assert len(set(transcript))==len(transcript)
    payload=''.join(sorted(transcript)).encode('ascii')
    if export is not None:
        export.write_bytes(payload)
    print('Terminal SHA-256',sha256(payload).hexdigest())
    print("c d ordinary_stage complete m_zero")
    for key in sorted(ordinary_counts):
        print(*key,ordinary_counts[key],complete_counts[key],zero_counts[key])
    print("Numbers of profiles",sum(ordinary_counts.values()),sum(complete_counts.values()))
    print("Distinct reduced determinants",len(dets),"range",min(dets),max(dets))
    histogram=''.join(f'{B} {dets[B]}\n' for B in sorted(dets))
    print('Histogram SHA-256',sha256(histogram.encode('ascii')).hexdigest())
    print('k distinct_rows max_class count when B=448*k^2')
    for key in sorted(squares,reverse=True):
        print(*key,squares[key])
    print("Full 29 by 29 determinant and price checks",checks)
    for B,q in TARGETS.items():
        print("q",q,"reduced determinant",B,"matches",dets[B])
    for entry in hits[:12]:
        print(entry)
    assert not hits and max(h for h,_,_ in squares)==45
    assert max(h for h,_,size in squares if size<=20)==41
    assert {(h,count,size) for h,count,size in squares if count>=7}=={(30,7,20)}
    assert sha256(payload).hexdigest()==EXPECTED
    print("Elapsed seconds",round(monotonic()-start,3))
    return dets,hits


if __name__=="__main__":
    from argparse import ArgumentParser
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",
                        help="Repeat determinant calculation and constraints at every terminal")
    parser.add_argument('--export',type=Path,help='write the sorted terminal transcript')
    args=parser.parse_args()
    verify(args.full,args.export)

