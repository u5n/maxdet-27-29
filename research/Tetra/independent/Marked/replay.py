"""Rescan all marked triples, verify the projected permutations by row
translations, and apply Burnside's lemma using cycle decompositions.
No part of the automorphism search is imported into this script.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import factorial
from sys import argv

HERE=Path(__file__).resolve().parent
I=range(28)
MASK=(1<<28)-1
TRIPLES=tuple(combinations(I,3))


def rows(X):
    return [sum((x>>i&1)<<j for j,x in enumerate(X)) for i in I]


def lift(X,index,p):
    assert sorted(p)==list(I)
    raw=rows([X[j] for j in p])
    oriented=tuple(x^MASK if x&1 else x for x in raw)
    # The first row remains zero, so any successful translating
    # mask must occur in the original normalized row set.
    assert 0 in oriented
    good=[f for f in index if all((x^f) in index for x in oriented)]
    assert len(good)==1
    q=tuple(index[x^good[0]] for x in oriented)
    assert sorted(q)==list(I)
    return q


def kind(X,triple):
    i,j,k=triple
    h=X[i]^X[j]^X[k]
    counts=Counter()
    plus=MASK
    for x in X:
        y=x^h
        n=28-2*y.bit_count()
        counts[abs(n)]+=1
        # Translate the new heavy columns to sum -12.
        if abs(n)==12:
            plus&=y if n==12 else MASK^y
    if counts=={0:3,4:24,20:1}:
        return 0
    assert counts=={0:3,4:22,12:3}
    assert plus.bit_count()<=1
    return 1+plus.bit_count()


def marks(p):
    single=[i for i in I if p[i]==i]
    yield from combinations(single,3)
    for i in I:
        j=p[i]
        if i>=j:
            continue
        k=p[j]
        if k==i:
            for a in single:
                yield tuple(sorted((a,i,j)))
        if k>i and p[k]==i:
            yield tuple(sorted((i,j,k)))


def generators(perms):
    """Find generators while explicitly checking closure."""
    identity=tuple(I)
    generated={identity}
    out=[]
    for p in sorted(perms):
        if p in generated:
            continue
        out.append(p)
        todo=[identity]
        generated={identity}
        for x in todo:
            for g in out:
                new=tuple(x[i] for i in g)
                if new not in generated:
                    assert new in perms
                    todo.append(new)
                    generated.add(new)
    assert generated==perms
    return out


def rooted(X,anchors):
    """Invariant with all points of an ordered tuple fixed.

    Initially colour every other vertex by its four-column weights
    with triples of anchors. The edges have weights with anchor pairs.
    Keep successively refining vertex classes by the multiset of
    incident edge weights and the colour at the opposite end.
    """
    vertices=[x for x in I if x not in anchors]
    def weight(i,j,k,l):
        return abs(28-2*(X[i]^X[j]^X[k]^X[l]).bit_count())
    colours={x:tuple(weight(x,i,j,k) for i,j,k in combinations(anchors,3))
             for x in vertices}
    edges={(x,y):tuple(weight(x,y,i,j) for i,j in combinations(anchors,2))
           for x in vertices for y in vertices if x!=y}
    frames=[]
    while True:
        rank={c:i for i,c in enumerate(sorted(set(colours.values())))}
        frames.append(tuple(sorted(colours.values())))
        new={x:(rank[colours[x]],tuple(sorted((rank[colours[y]],edges[x,y])
                                             for y in vertices if x!=y)))
             for x in vertices}
        if len(set(new.values()))==len(rank):
            frames.append(tuple(sorted(new.values())))
            return tuple(frames)
        colours=new


def chain(perms,colours,X):
    """Upper bound group order using the colours of admissible marks.

    By separate.py the marked-orbit identifiers of admissible triples
    must be preserved by every projected automorphism. Bound successive
    point stabilizers using incidence profiles derived from these IDs.
    """
    star=[[] for _ in I]
    lines=[[[] for _ in I] for _ in I]
    for (i,j,k),u in colours.items():
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            star[a].append(u)
            lines[a][b].append(u)
            lines[b][a].append(u)
    for a in I:
        star[a].sort()
        for v in lines[a]:
            v.sort()
    free=set(I)
    fixed=[]
    subgroup=perms
    product=1
    while free:
        cells={}
        for a in sorted(free):
            signature=(tuple(star[a]),tuple(tuple(lines[a][b]) for b in fixed),
                       tuple(colours.get(tuple(sorted((a,b,c))),-1)
                             for b,c in combinations(fixed,2)),
                       tuple(abs(28-2*(X[a]^X[b]^X[c]^X[d]).bit_count())
                             for b,c,d in combinations(fixed,3)))
            cells.setdefault(signature,[]).append(a)
        if len(cells)==len(free):
            assert len(subgroup)==1
            break
        candidates=[]
        for cell in cells.values():
            a=cell[0]
            images={p[a] for p in subgroup}
            assert images<=set(cell)
            if len(images)==len(cell):
                candidates.append((len(cell),a))
        while not candidates:
            # Refine by the multiset of incidences to a free second
            # point, retaining the cell to which that point belongs.
            cid={a:i for i,cell in enumerate(cells.values()) for a in cell}
            refined={}
            for a in free:
                edges=[]
                for b in free:
                    if a==b:
                        continue
                    edge=(cid[b],tuple(lines[a][b]),
                          tuple(colours.get(tuple(sorted((a,b,c))),-1) for c in fixed),
                          tuple(abs(28-2*(X[a]^X[b]^X[c]^X[d]).bit_count())
                                for c,d in combinations(fixed,2)))
                    edges.append(edge)
                key=(cid[a],tuple(sorted(edges)))
                refined.setdefault(key,[]).append(a)
            for cell in refined.values():
                a=cell[0]
                images={p[a] for p in subgroup}
                assert images<=set(cell)
                if len(images)==len(cell):
                    candidates.append((len(cell),a))
            if not candidates and len(refined)==len(cells):
                # Compare rooted invariants after tentatively fixing
                # each possible next point. This resolves a 13+13 split.
                refined={}
                for a in free:
                    key=(cid[a],rooted(X,fixed+[a]))
                    refined.setdefault(key,[]).append(a)
                assert len(refined)>len(cells)
            cells=refined
        length,a=max(candidates)
        product*=length
        fixed.append(a)
        free.remove(a)
        subgroup=[p for p in subgroup if p[a]==a]
        assert len(subgroup)*product==len(perms)
    assert product==len(perms)
    return len(fixed)


def check_leaders(types,perms,leaders,counts,stabs,X):
    gens=generators(perms)
    checked=set()
    colours={}
    components=Counter()
    selected=0
    for j,t in enumerate(TRIPLES):
        if t in checked:
            continue
        checked.add(t)
        todo=[t]
        k=types[t]
        for x in todo:
            for g in gens:
                new=tuple(sorted(g[i] for i in x))
                assert types[new]==k
                if new not in checked:
                    checked.add(new)
                    todo.append(new)
        components[k]+=1
        assert len(perms)%len(todo)==0
        if k:
            selected |= 1 << j
            stabs[k][len(perms)//len(todo)]+=1
            for m in todo:
                colours[m]=j
    assert checked==set(TRIPLES)
    assert tuple(components[j] for j in range(3))==counts
    assert selected==leaders
    return chain(perms,colours,X)


def main(path,actions,leaders):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    catalogue=[tuple(map(int,row.split())) for row in (HERE/'columns.txt').read_text().splitlines()]
    reports=[tuple(map(int,row.split())) for row in path.read_text().splitlines()]
    selectors=leaders.read_text().splitlines()
    assert len(reports)==len(catalogue)==len(selectors)==487
    assert all(len(line)==819 for line in selectors)
    stabs=[Counter() for _ in range(3)]
    orders=Counter()
    depths=Counter()
    totals=Counter()
    descendant=one=0
    with actions.open() as f:
        for row,(X,report) in enumerate(zip(catalogue,reports)):
            i,nodes,tests,g,bad,bad_orbits,a,a_orbits,b,b_orbits=report
            assert tests==g and row==i
            orders[g]+=1
            types={t:kind(X,t) for t in TRIPLES}
            assert Counter(types.values())==Counter({0:bad,1:a,2:b}),(i,Counter(types.values()),report)
            index={x:i for i,x in enumerate(rows(X))}
            fixed=Counter()
            sums=singles=0
            seen=set()
            for _ in range(g):
                p=tuple(map(int,next(f).split()))
                assert p not in seen
                seen.add(p)
                q=lift(X,index,p)
                count=sum(p[t]==t for t in I)
                singles+=count
                sums+=count*sum(q[t]==t for t in I)
                for t in marks(p):
                    fixed[types[t]]+=1
            assert tuple(fixed[j] for j in range(3))==(g*bad_orbits,g*a_orbits,g*b_orbits)
            assert singles%g==sums%g==0
            depth=check_leaders(types,seen,int(selectors[i],16),
                                (bad_orbits,a_orbits,b_orbits),stabs,X)
            depths[depth]+=1
            one+=singles//g
            descendant+=sums//g
            totals.update({0:bad_orbits,1:a_orbits,2:b_orbits})
        assert f.read()==""
    assert one==7570 and descendant==208310
    assert totals==Counter({0:48627,1:771410,2:48100})
    print("Verified stabilizer chain depths",sorted(depths.items()))
    print("Projected permutation group orders",sorted(orders.items()))
    print("Orbits of single columns",one)
    print("Orbits of row-column pairs (descendants)",descendant)
    print("Marked triple orbit totals",sorted(totals.items()))
    print("Admissible HT classes",totals[1]+totals[2])
    print("Admissible H classes",2*(totals[1]+totals[2]))
    for k,tag in [(1,10),(2,21)]:
        print("Stabilizers for type",tag,sorted(stabs[k].items()))
        assert sum(stabs[k].values())==totals[k]
    labelled=0
    for size,count in (stabs[1]+stabs[2]).items():
        assert factorial(29)**2%size==0
        labelled+=2*(factorial(29)**2//size)*count
    print("Normalized labelled count",labelled)
    print("Full labelled count",labelled*2**57)


if __name__=='__main__':
    main(Path(argv[1]),Path(argv[2]),Path(argv[3]))
