"""Compute changes at Hamming distance 32 preserving both Grams."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from sys import argv
from replay import I,TRIPLES,rows,lift,marks
from locate import graph,match,lift as lift_between

HERE=Path(__file__).resolve().parent
X=[tuple(map(int,r.split())) for r in (HERE/'columns.txt').read_text().splitlines()]
ORDERS=[int(r.split()[3]) for r in (HERE/'orbits.txt').read_text().splitlines()]
HINTS=(HERE/'index.txt').read_text().splitlines()
LEADERS=[int(r,16) for r in (HERE/'leaders.txt').read_text().splitlines()]
OFFSETS=[sum(n.bit_count() for n in LEADERS[:a]) for a in range(487)]
proposals={}
actions={}
owners={}
kind={}
stab={}
edges=defaultdict(Counter)
triples={t:i for i,t in enumerate(TRIPLES)}


def read_actions(path):
    count=0
    with path.open() as inp:
        for h,n in enumerate(ORDERS):
            perms=[tuple(map(int,next(inp).split())) for _ in range(n)]
            assert len(set(perms))==n
            good=[]
            for p in perms:
                if sum(p[i]==i for i in I)!=12 or any(p[p[i]]!=i for i in I):
                    continue
                q=lift(X[h],{v:i for i,v in enumerate(rows(X[h]))},p)
                assert sum(q[i]==i for i in I)==12 and all(q[q[i]]==i for i in I)
                good.append((p,q))
                count+=1
            if good:
                proposals[h]=good
                actions[h]=perms
        assert not inp.read()
    print("Bases carrying the relevant involutions",sorted(proposals))
    print("Involutions in these bases",count)


def prepare():
    from replay import kind as family
    for h in proposals:
        owner={}
        n=LEADERS[h]
        z=OFFSETS[h]
        while n:
            bit=n&-n
            n ^= bit
            mark=TRIPLES[bit.bit_length()-1]
            tag=family(X[h],mark)
            assert tag in (1,2)
            kind[z]=10 if tag==1 else 21
            stab[z]=0
            for p in actions[h]:
                t=tuple(sorted(p[i] for i in mark))
                assert owner.setdefault(t,z)==z
                if mark==t:
                    stab[z]+=1
            z+=1
        owners[h]=owner


def pairs(p):
    return [(i,j) for i,j in enumerate(p) if i<j]


def block(H,p,q):
    # Normalize H at a fixed row and a fixed column.
    a=next(i for i in I if q[i]==i)
    b=next(i for i in I if p[i]==i)
    K=[[1-2*((H[j]^H[b])>>i&1 ^ (H[j]^H[b])>>a&1) for j in I] for i in I]
    assert all(K[i][j]==K[q[i]][p[j]] for i in I for j in I)
    B=[[(K[i][j]-K[ii][j])//2 for j,jj in pairs(p)] for i,ii in pairs(q)]
    assert len(B)==8 and all(len(u)==8 and u.count(0)==1 for u in B)
    assert all(sum(a*b for a,b in zip(u,v))==0 for u,v in combinations(B,2))
    return B


def align(B):
    # Pair a column orbit to each successive row orbit. After
    # normalizing the diagonal blocks the other entries must be skew.
    chosen=[]
    def go(i):
        if i==8:
            yield tuple(chosen)
            return
        for j in range(8):
            if j in chosen or not B[i][j]:
                continue
            if any(B[i][k]*B[b][k]+B[b][j]*B[i][j] for b,k in enumerate(chosen)):
                continue
            chosen.append(j)
            yield from go(i+1)
            chosen.pop()
    choices=list(go(0))
    assert len(choices)==len(set(choices))==14
    return choices


transposed={}
def base(Y):
    # Match transposes so that the returned row permutation is
    # a column permutation from Y to the catalogue base.
    h=HINTS.index(graph(Y)[0])
    assert h in owners
    U=rows(Y)
    _,P,V=graph(U)
    if h not in transposed:
        W=rows(X[h])
        _,Q,Z=graph(W)
        transposed[h]=(W,Q,Z)
    W,Q,Z=transposed[h]
    p=match(U,P,V,W,Q,Z)
    assert p is not None and sorted(p)==list(I)
    assert lift_between(Y,X[h],p) is not None
    return h,p


def change(H,p,q,perm):
    Y=list(H)
    C=pairs(p)
    for (i,ii),w in zip(pairs(q),perm):
        a,b=C[w]
        mask=(1<<i)|(1<<ii)
        Y[a]^=mask
        Y[b]^=mask
    assert all((u^v).bit_count()==14 for u,v in combinations(Y,2))
    return Y,base(Y)


def matrix(H,m):
    i,j,k=m
    mask=(1<<28)-1
    a=H[i]^H[k]
    b=H[j]^H[k]
    c=H[i]^H[j]^H[k]
    V=[v^c for t,v in enumerate(H) if t not in m]
    V=[v^mask if v.bit_count()<14 else v for v in V]
    L=[v for v in V if v.bit_count()==16]
    T=[v for v in V if v.bit_count()==20]
    assert (len(L),len(T))==(22,3)
    W=[((1<<29)-1)^((a^(mask*x))&(b^(mask*y))) for x,y in ((1,1),(1,0),(0,1),(0,0))]
    return L+W+T


def check(M,N):
    delta=tuple(a^b for a,b in zip(M,N))
    assert sum(x.bit_count() for x in delta)==32
    nonzero=Counter(x for x in delta if x)
    assert len(nonzero)==8 and all(v==2 and x.bit_count()==2 for x,v in nonzero.items())
    assert sum(nonzero.keys()).bit_count()==16
    def gram(U):
        return [(a^b).bit_count() for a,b in combinations(U,2)]
    def trans(U):
        return [sum((x>>i&1)<<j for j,x in enumerate(U)) for i in range(29)]
    assert gram(M)==gram(N) and gram(trans(M))==gram(trans(N))
    return delta


def transitions():
    differences=defaultdict(set)
    n=0
    for h,proj in proposals.items():
        for p,q in proj:
            valid={m:owners[h][m] for m in marks(p) if m in owners[h]
                   and LEADERS[h]>>triples[m]&1}
            B=block(X[h],p,q)
            for choice in align(B):
                n+=1
                Y,(j,cols)=change(X[h],p,q,choice)
                for m,z in valid.items():
                    t=tuple(sorted(cols[i] for i in m))
                    y=owners[j][t]
                    assert kind[y]==kind[z]
                    delta=check(matrix(X[h],m),matrix(Y,m))
                    assert delta not in differences[z]
                    differences[z].add(delta)
                    edges[z][y]+=1
    print("Base changes",n,"representative changes verified",sum(map(len,differences.values())))


def report():
    for k in (10,21):
        vertices={z for z in edges if kind[z]==k}
        degrees=Counter(sum(edges[z].values()) for z in vertices)
        sizes=Counter()
        n=len(vertices)
        selfloop=sum(edges[z][z]>0 for z in vertices)
        raw=0
        for z in sorted(vertices):
            for y in edges[z]:
                assert z in edges[y] and edges[z][y]*stab[y]==edges[y][z]*stab[z]
                raw+=z<y
        while vertices:
            z=vertices.pop()
            component=[z]
            for a in component:
                for b in edges[a]:
                    if b in vertices:
                        vertices.remove(b)
                        component.append(b)
            sizes[len(component)]+=1
        print("Type",k,"classes",n,"individual moves",sorted(degrees.items()))
        print("Classes with internal neighbors",selfloop,"distinct-class edges",raw)
        print("Components by number of classes",sorted(sizes.items()))
    assert len(edges)==1532
    assert sum(sum(d.values()) for d in edges.values())==21504
    print('Verified balanced directed multiplicities for all edges')
    return ''.join(f'{z} {kind[z]} '+ ' '.join(f'{y}*{n}' for y,n in sorted(d.items()))+'\n'
                   for z,d in sorted(edges.items()))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    read_actions(Path(argv[1]))
    prepare()
    transitions()
    data=report()
    Path(argv[2]).write_text(data)

