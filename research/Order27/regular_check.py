#!/usr/bin/env python3
"""Exact finite checks for the order-27 regularity note.

Standard-library Python only. No Lean statement depends on this script.
Graphs may be repeated. A terminal count need not count isomorphism types.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertion checking enabled")

R=198087192576


def integral(p, factors):
    """Lower bound on integral from 0 to 1/6 of x^p prod_j 1/(1+f_j*x).

    Apply Jensen's inequality on eight subintervals. The density is x^p.
    The product of reciprocal affine factors is log convex for f_j >= 0.
    """
    assert p>=0 and all(x>=0 for x in factors)
    total=F()
    for i in range(8):
        a,b=F(i,48),F(i+1,48)
        mass=(b**(p+1)-a**(p+1))/(p+1)
        mean=(b**(p+2)-a**(p+2))/(p+2)/mass
        total+=mass/prod(1+d*mean for d in factors)
    return total


def arithmetic():
    b3=F(6**27,R**2)*F(3,2)**9
    assert b3==F(531441,529984)
    assert (F(6**27,R**2)*F(25,13))**7*F(13,6)**27<1
    assert 81*(F(1,72)-F(10,3)*F(1,648))<1
    assert F(169,72)*F(9,16)**2>F(13,25)
    tilt=F(32,175*216)
    costs=[tilt*F((d-3)**2,6+d)+F(128,648*(8+d)**2) for d in range(1,31)]
    assert min(costs)==F(929,637875)
    assert min(4*tilt,2*min(costs))>b3-1
    assert F(4,3)*F(54,5)**2<162 and F(4,3)*9**2==108
    assert F(108,1)/F(7,2)**2<9
    # Explicit solution for the four-block Gram.
    a,b=F(13,294),F(2,49)
    s=6*a+21*b
    assert s==F(55,49) and 48*a-s==52*b-s==1
    # Anchor c = 5. Compare fifth powers before taking a logarithm.
    b=F(133,125)
    assert 1<(F(6**27,R**2)*F(17,11))**5*F(11,6)**27<b**5
    gap=F(621,10000)
    assert (b-1/b)/2<gap
    g0=90*(integral(2,[5,5])+2*integral(3,[5,5,5]))
    g1=4*integral(1,[5])+38*integral(2,[5,5])+80*integral(3,[5,5,7])
    assert min(g0,g1)>gap
    print('exact rational comparisons passed')
    print('c = 3, minimum cost of one marked center',min(costs))
    print('c = 5, both integrated losses above',gap)
    for k in range(3):
        assert 152-9*(5-k)+12<150
        for pinned in range(k+1):
            u=25-5*k+pinned
            marked=10-4*pinned
            lower=6+pinned+min(9*b+u-5*b+max(0,u-5*b-marked)
                               for b in range(u//5+1))
            assert lower>20

def graphs(degrees,atleast=0,avoid=4):
    """Cover simple unlabeled graphs with this sorted degree sequence.

    Take the largest strict upper triangle in lexicographic order under
    permutations preserving the degrees. Inside a cell of unseen vertices
    with the same degree and the same earlier neighbors, any new neighbors
    must come first. Consecutive vertices of the same prescribed degree
    must have decreasing neighbor rows after their two columns are omitted.
    Both requirements follow just by swapping two vertices.
    """
    d=tuple(degrees)
    n=len(d)
    assert d==tuple(sorted(d,reverse=True))
    if not n:
        if atleast<=0:yield (),0
        return
    if d[0]>=n or sum(d)%2:return
    bit=tuple(1<<(n-1-i) for i in range(n))
    rem=list(d);row=[0]*n
    def choose(groups,k):
        if not groups:
            if not k:yield ()
            return
        c=groups[-1]
        for j in range(max(0,k-sum(map(len,groups[:-1]))),min(k,len(c))+1):
            for part in choose(groups[:-1],k-j):yield part+tuple(c[:j])
    def complete(i,tri):
        if i==n:
            if tri>=atleast:yield tuple(row),tri
            return
        groups=[];need=[]
        for j in range(i+1,n):
            if rem[j]==0:continue
            if rem[j]>n-1-i:return
            if rem[j]==n-1-i:
                need.append(j)
                continue
            if not groups or d[groups[-1][0]]!=d[j] or row[groups[-1][0]]!=row[j]:
                groups.append([])
            groups[-1].append(j)
        k=rem[i]-len(need)
        if k<0 or k>sum(map(len,groups)):return
        for part in choose(groups,k):
            dest=part+tuple(need)
            v=sum(bit[j] for j in dest)
            if i and d[i-1]==d[i] and row[i-1]&~bit[i] < ((row[i]|v)&~bit[i-1]):continue
            # A newly completed clique has its two largest labels i,j.
            extra=0;valid=True
            for j in dest:
                common=row[i]&row[j]
                m=common.bit_count()
                extra+=m
                if m>=avoid-2:
                    for t in combinations((l for l in range(i) if common&bit[l]),avoid-2):
                        if all(row[a]&bit[b] for a,b in combinations(t,2)):
                            valid=False;break
                    if not valid:break
            if not valid:continue
            row[i]|=v
            for j in dest:
                rem[j]-=1
                row[j]|=bit[i]
            # Remaining triangles have one old vertex or no old vertex.
            # This loose count suffices to keep the search small.
            allow=True
            if tri+extra<atleast:
                remain=range(i+1,n)
                cap=sum(comb(rem[j],2) for j in remain)//3
                cap+=sum(comb((row[j]&(bit[i]-1)).bit_count(),2) for j in range(i+1))
                allow=tri+extra+cap>=atleast
            if allow:yield from complete(i+1,tri+extra)
            row[i]^=v
            for j in dest:
                rem[j]+=1
                row[j]^=bit[i]
    yield from complete(0,0)

def miniature():
    """Test the pruning implementation against all 32,768 graphs on six labeled vertices.

    The independent oracle closes each orbit under swaps of consecutive labels,
    without testing any lexicographic or degree constraints. This is a test,
    not a premise for the larger covering argument.
    """
    n=6
    edges=list(combinations(range(n),2))
    index={e:i for i,e in enumerate(edges)}
    def mask(vertices):
        return sum(1<<index[e] for e in combinations(vertices,2))
    triangles=[mask(s) for s in combinations(range(n),3)]
    cliques={q:[mask(s) for s in combinations(range(n),q)] for q in (4,5)}
    swaps=[]
    for i in range(n-1):
        perm=list(range(n))
        perm[i],perm[i+1]=perm[i+1],perm[i]
        swaps.append([1<<index[tuple(sorted((perm[u],perm[v])))] for u,v in edges])
    root={}
    oracle={}
    for key in range(1<<len(edges)):
        if key in root:continue
        stack=[key]
        root[key]=key
        while stack:
            x=stack.pop()
            for table in swaps:
                y=sum(code for j,code in enumerate(table) if x&(1<<j))
                if y not in root:
                    root[y]=key
                    stack.append(y)
                else:assert root[y]==key
        d=[0]*n
        for j,(u,v) in enumerate(edges):
            if key&(1<<j):
                d[u]+=1
                d[v]+=1
        tri=sum(key&t==t for t in triangles)
        for avoid,family in cliques.items():
            if any(key&c==c for c in family):continue
            degree=tuple(sorted(d,reverse=True))
            oracle.setdefault((degree,avoid),{})[key]=tri
    assert len(root)==32768 and len(set(root.values()))==156
    cases=0
    for (degree,avoid),targets in oracle.items():
        for cutoff in range(max(targets.values())+2):
            observed={}
            for rows,t in graphs(degree,cutoff,avoid):
                key=sum(1<<j for j,(u,v) in enumerate(edges) if rows[u]&(1<<(n-1-v)))
                assert tuple(x.bit_count() for x in rows)==degree
                assert all(bool(rows[u]&(1<<(n-1-v)))==bool(rows[v]&(1<<(n-1-u)))
                           for u,v in edges)
                observed[root[key]]=t
            assert observed=={x:t for x,t in targets.items() if t>=cutoff}
            cases+=1
    print('six-vertex independent test, 32768 labeled graphs, 156 orbits, queries',cases)

def exceptional():
    # Check a slightly larger set than needed. The analytic threshold is 50.
    # Enumerate from 48 and verify the determinant test on this larger set.
    checked=0
    for a in [-1,2]:
        for k in [3,4]:
            n=27-5*k
            options=[(0,0)] if a==2 else [(0,0),(1,0),(2,0),(2,1)]
            for pinned,share in options:
                h=2-pinned
                d=[5 if a==-1 else 2]*h + [3]*(pinned-2*share)+[2]*share
                d=sorted(d+[4]*(n-len(d)),reverse=True)
                pair=[j for j,t in enumerate(d) if t==(2 if a==2 else 5)]
                count=0
                for rows,t in graphs(d,48-10*k-(4 if a==2 else 0),5):
                    if h==2:
                        i,j=pair
                        if rows[i]&(1<<(n-1-j)):continue
                        c=(rows[i]&rows[j]).bit_count()
                    elif h==1:
                        c=int(bool(rows[pair[0]]&(1<<(n-1-d.index(3)))))
                    else:c=share
                    count+=1
                    if t+10*k+a*c>=48:
                        marked_candidate(a,k,pinned,share,rows,d,t+10*k+a*c)
                print('marked',a,'K5',k,'pinned',pinned,'share',share,'terminal',count,flush=True)
                checked+=count
    return checked

def determinant(a):
    """Fraction-free elimination. All matrices checked here are diagonally dominant or positive definite."""
    a=[row[:] for row in a]
    n=len(a);p=1
    for i in range(n-1):
        q=a[i][i]
        assert q>0
        for j in range(i+1,n):
            for k in range(i+1,n):
                a[j][k],rem=divmod(a[j][k]*q-a[j][i]*a[i][k],p)
                assert not rem
        p=q
    return a[-1][-1]

def block(n):
    return [[int(i==j)*7 for j in range(n)] for i in range(n)]

def join(B,i,j,a=1):
    assert i!=j and not B[i][j]
    B[i][j]=B[j][i]=a

def clique(B,vertices):
    for i,j in combinations(vertices,2):join(B,i,j)

def induced(rows,size):
    n=len(rows)
    B=block(size)
    for i,j in combinations(range(n),2):
        if rows[i]&(1<<(n-1-j)):join(B,i,j)
    return B

def check_B(B,k):
    # The missing k components are copies of K5. All retained rows sum to 11.
    assert all(sum(row)==11 for row in B)
    assert all(B[i][j]==B[j][i] for i,j in combinations(range(len(B)),2))
    assert len(B)==27-5*k
    v=17*11**(k-1)*6**(4*k)*determinant(B)
    return v, v>=R*R and isqrt(v)**2==v

marks=Counter()
def marked_candidate(a,k,pinned,share,rows,d,tri):
    n=len(rows)
    B=induced(rows,n+5*pinned)
    pair=[j for j,t in enumerate(d) if t==(2 if a==2 else 5)]
    ends=[j for j,t in enumerate(d) if t==3] if not share else [d.index(2)]*2
    for i in range(pinned):
        m=n+5*i
        clique(B,range(m,m+5))
        join(B,m,ends[i])
        pair.append(m)
    join(B,*pair,a)
    value,hit=check_B(B,k-pinned)
    assert tri<50 and value<R**2
    marks[(a,k,pinned,tri)]+=1
    assert not hit,(a,k,pinned,share,rows,d,tri,value)


def configurations(k):
    """All residual degree multisets and block counts satisfying the counting bounds."""
    n=27-5*k
    for b in range(n//5+1):
        for a in range((n-5*b)//4+1):
            for o in range((n-5*b-4*a)//6+1):
                r=n-5*b-4*a-6*o
                ports=2*b+4*a
                for n1,n2,n3,n4 in product(range(min(ports,r)+1),repeat=4):
                    n0=r-n1-n2-n3-n4
                    counts=n0,n1,n2,n3,n4
                    if n0<0 or any(t and 4-i>=r for i,t in enumerate(counts)):continue
                    used=n1+2*n2+3*n3+4*n4
                    if used%2 or used>ports:continue
                    if a+b==1 and used!=ports:continue
                    if a==1 and b==1 and used<2:continue
                    paired=min(2*a,n2+n3+min(a,2)*n4)
                    need=40-10*k-7*b-4*a-8*o-paired
                    if 5*(4*r-3*need)<4*r+3*n1+11*n2+16*n3+16*n4:continue
                    if need>comb(r,3):continue
                    degrees=tuple(4-i for i,t in enumerate(counts) for _ in range(t))
                    yield b,a,o,degrees,need

def pairings(b,a,degrees):
    """Multigraph of incidences on free blocks and the labeled residual vertices."""
    count=b+a
    rem=[2]*b+[4]*a+[4-i for i in degrees]
    bag=[]
    def connect(i,j,pairs):
        if i==count:
            if not any(rem):yield tuple(bag),pairs
            return
        if not rem[i]:
            yield from connect(i+1,i+2,pairs)
            return
        if j==len(rem) or rem[i]>sum(rem[j:]):return
        for t in range(1+min(rem[i],rem[j],2 if j>=count else 4)):
            rem[i]-=t;rem[j]-=t
            if t:bag.append((i,j,t))
            yield from connect(i,j+1,pairs+int(i>=b and j>=count and t==2))
            if t:bag.pop()
            rem[i]+=t;rem[j]+=t
    yield from connect(0,1,0)

def build(b,a,o,rows,links):
    r=len(rows)
    n=5*b+4*a+6*o+r
    B=induced(rows,n)
    first=r
    ends=[]
    for _ in range(b):
        clique(B,range(first,first+5))
        B[first][first+1]=B[first+1][first]=0
        ends.append([first,first+1])
        first+=5
    for _ in range(a):
        clique(B,range(first,first+4))
        ends.append(list(range(first,first+4)))
        first+=4
    for _ in range(o):
        for i,j in combinations(range(6),2):
            if i//2!=j//2:join(B,first+i,first+j)
        first+=6
    for u,v,h in links:
        for _ in range(h):
            join(B,ends[u].pop(),ends[v].pop() if v<len(ends) else v-len(ends))
    assert not any(ends)
    return B

def ordinary():
    high=set()
    total=0
    for k in range(5):
        counts=Counter()
        for b,a,o,d,need in configurations(k):
            counts['configs']+=1
            patterns=list(pairings(b,a,d))
            if not patterns:continue
            lower=max(0,need)
            for rows,t in graphs(d,lower,4):
                counts['R']+=1
                for links,p in patterns:
                    tri=10*k+7*b+4*a+8*o+t+p
                    if tri<40:continue
                    assert k>=1
                    B=build(b,a,o,rows,links)
                    v,hit=check_B(B,k)
                    counts['terminal']+=1
                    if v>=R**2:
                        counts['large']+=1
                        high.add((k,determinant(B)))
                    if isqrt(v)**2==v:counts['square']+=1
                    assert not hit,(k,b,a,o,d,rows,links,p,t,v)
        print('ordinary K5',k,dict(counts),flush=True)
        total+=counts['terminal']
    return total,high


def direct():
    """Bypass the block and deficit pruning for 7 and 12 remaining vertices."""
    high=set()
    for k in [3,4]:
        n=27-5*k
        total=0
        for rows,t in graphs([4]*n,40-10*k,5):
            B=induced(rows,n)
            assert t==sum(B[i][j]*B[j][u]*B[i][u]
                          for i,j,u in combinations(range(n),3))
            value,hit=check_B(B,k)
            total+=1
            assert not hit
            if value>=R**2:
                high.add((k,determinant(B)))
        print('direct K5',k,'terminal',total)
    return high


def main():
    arithmetic()
    miniature()
    count=exceptional()
    print('special edge, relaxed diagnostic from 48',count,'and at least 50',0)
    print('special edge, checked weighted counts',dict(marks))
    n,high=ordinary()
    assert n==423
    other=direct()
    assert high==other and len(high)==9
    print('All high ordinary determinant values, with no square')
    print('K5 det(B_remaining) D(G) floor_sqrt')
    assert [(k,v) for k,v in high if v%17==0]==[(3,8814826944)]
    assert 8814826944 == 2**6*3**5*7*11*17*433
    for k,v in sorted(high):
        d=17*11**(k-1)*6**(4*k)*v
        q=isqrt(d)
        assert R**2<=d and q*q<d<(q+1)**2
        print(k,v,d,q)
    print('All auxiliary checks passed.')


if __name__=='__main__':
    main()
