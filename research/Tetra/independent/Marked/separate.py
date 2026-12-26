"""Separate all selected marks by exact, untruncated invariants.

The unordered multiset codes are Python tuples. Distinct tuples are
never identified, even when their Python hash values agree. This
check reads no permutation lists and does no automorphism search.
"""
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent
I=range(28)
TRIPLES=tuple(combinations(I,3))
PAIR_IDS={}


def pair_code(X,i,j):
    """Distance profiles on the graph associated to the pair i,j."""
    vertices=[a for a in I if a not in (i,j)]
    adj=[0]*28
    val=X[i]^X[j]
    for a,b in combinations(vertices,2):
        t=abs(28-2*(val^X[a]^X[b]).bit_count())
        assert t in (4,12,20)
        if t>4:
            adj[a] |= 1<<b
            adj[b] |= 1<<a
    labels=[]
    for a in vertices:
        visited=0
        front=1<<a
        assert adj[a].bit_count() in (1,3)
        code=1
        while front:
            visited |= front
            code=32*code+front.bit_count()
            near=0
            while front:
                nxt=front&-front
                near |= adj[nxt.bit_length()-1]
                front ^= nxt
            front=near&~visited
        labels.append(code)
    profile=tuple(sorted(labels))
    return PAIR_IDS.setdefault(profile,1+len(PAIR_IDS))


def separate(X,n):
    pairs=[[0]*28 for _ in I]
    for i,j in combinations(I,2):
        pairs[i][j]=pairs[j][i]=pair_code(X,i,j)
    profiles=[tuple(sorted(r)) for r in pairs]
    matrix=tuple(sorted(profiles))
    local={}
    vertices=[local.setdefault(p,len(local)) for p in profiles]
    found=set()
    while n:
        bit=n&-n
        n ^= bit
        i,j,k=TRIPLES[bit.bit_length()-1]
        val=X[i]^X[j]^X[k]
        labels=[]
        for a,u in enumerate(pairs):
            adj=tuple(sorted((u[i],u[j],u[k])))
            t=abs(28-2*(val^X[a]).bit_count())
            labels.append((vertices[a],adj,t))
        code=tuple(sorted(labels))
        assert code not in found
        found.add(code)
    return matrix,len(found)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    X=[tuple(map(int,row.split())) for row in (HERE/'columns.txt').read_text().splitlines()]
    rep=[int(line,16) for line in (HERE/'leaders.txt').read_text().splitlines()]
    assert len(X)==len(rep)==487
    bases=set()
    total=0
    for Y,n in zip(X,rep):
        matrix,count=separate(Y,n)
        assert matrix not in bases
        bases.add(matrix)
        total+=count
    assert total==819510
    print("Exact pair graph labels",len(PAIR_IDS))
    print("Exact distinct base profiles",len(bases))
    print("Exact distinct admissible marked profiles",total)


if __name__=='__main__':
    main()
