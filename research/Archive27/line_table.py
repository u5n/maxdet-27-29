"""Read the 27 by 27 witnesses directly from the numeric Lean literals.

Checks the two Grams, orientation, signed normalization and determinant.
Canonicalizes the final six by six corner by all 720 row permutations.
No execution of Lean syntax or access to the source archive is needed.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
from hashlib import sha256
import re

HERE=Path(__file__).resolve().parent
I=range(27)
BLOCKS=range(4)
MASK=(1<<27)-1
SUMS=(7,-1,-9,-17,3,-5,-13)
TARGET=((7,1,-1),(-1,7,1),(1,-1,7))


def parse():
    seed=(HERE/"Seed.lean").read_text()
    paths=(HERE/"Paths.lean").read_text()
    data={0:int(re.search(r'def seedBits : ℕ := (\d+)',seed)[1])}
    for i,x in re.findall(r'private def w(\d+) : ℕ := (\d+)',paths):
        assert int(i)==len(data)
        data[int(i)]=int(x)
    marker=r'private theorem result(\d+) : Reached \(\((\d), (\d), (\d)\),(true|false),(true|false)\) :=\s+⟨mat w(\d+),p(\d+),by decide'
    winners=[]
    for pos,a,b,d,f,g,i,j in re.findall(marker,paths):
        assert int(pos)==len(winners) and i==j
        labels=(int(a),int(b),int(d),int(f=='true'),int(g=='true'))
        M=tuple((data[int(i)]>>(27*k))&MASK for k in I)
        assert tag(M,transpose(M))==labels
        winners.append(int(i))
    assert len(winners)==len(set(winners))==31
    assert len(data)==96
    return data,winners


def transpose(X):
    return tuple(sum(((X[j]>>i)&1)<<j for j in I) for i in I)


def determinant(X):
    a=[[1-2*((mask>>j)&1) for j in I] for mask in X]
    den=sgn=1
    for i in range(26):
        p=next(k for k in range(i,27) if a[k][i])
        if i!=p:
            a[i],a[p]=a[p],a[i]
            sgn=-sgn
        for k in range(i+1,27):
            for j in range(i+1,27):
                a[k][j],rem=divmod(a[k][j]*a[i][i]-a[k][i]*a[i][j],den)
                assert not rem
        den=a[i][i]
    return sgn*a[-1][-1]


def verify(X,Y):
    for A in X,Y:
        for i,x in enumerate(A):
            assert x.bit_count()%2==0
            for j in range(i):
                assert (x^A[j]).bit_count()==(12 if i//7==j//7 else 14)
    for j,y in enumerate(Y):
        sums=[sum(1-2*((y>>i)&1) for i in range(7*k,min(27,7*k+7))) for k in BLOCKS]
        assert all(sums[k]-sums[3]==(-7 if j>=21 else TARGET[k][j//7]) for k in range(3))
    value=determinant(X)
    assert abs(value)==13293406466724593664
    return value


def corner(X):
    small=tuple(x>>21 for x in X[21:])
    bits=tuple(tuple(x>>i&1 for x in small) for i in range(6))
    return min(tuple(sorted(sum(x[k]<<i for i,k in enumerate(p)) for x in bits))
               for p in permutations(range(6)))


def histogram(X):
    C=Counter(27-2*x.bit_count() for x in X)
    assert set(C)<=set(SUMS)
    return tuple(C[s] for s in SUMS)


def triples(X):
    # A pointwise product of three rows has k negative entries precisely
    # when their negative-position masks have XOR of weight k.
    counts=Counter((x^y^z).bit_count() for x,y,z in combinations(X,3))
    return tuple(counts[k] for k in (14,18,20))


def tag(X,Y):
    a,b=[sum(v for x in A[21:] if (v:=(x>>21).bit_count())>1) for A in (Y,X)]
    z=sum((x>>21).bit_count() for x in X[21:])-a-b
    return (a,b,z,int(any(x.bit_count()==22 for x in X)),
            int(any(y.bit_count()==22 for y in Y)))


def compute():
    data,winners=parse()
    corners,lines,unordered=set(),set(),set()
    keys=set()
    rows=[]
    for i,n in data.items():
        X=tuple((n>>(27*k))&MASK for k in I)
        assert 0<=n<1<<729
        Y=transpose(X)
        det=verify(X,Y)
        u=histogram(X)
        v=histogram(Y)
        key=tag(X,Y)
        h=triples(X)
        t=triples(Y)
        keys.update((h,t))
        if i in winners:
            corners.add(corner(X))
            lines.add((u,v))
            unordered.add(tuple(sorted((u,v))))
        rows.append([i,winners.index(i) if i in winners else -1,*key,*u,*v,*h,*t,det,*X])
    print("31 selected endpoints",len(corners),"corner types",len(lines),
          "oriented line profiles",len(unordered),"up to transposition")
    print("Distinct row-triple keys across 96 nodes and their transposes",len(keys))
    assert len(keys)==192
    assert (len(corners),len(lines),len(unordered))==(17,31,21)
    return rows


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    p=ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    rows=compute()
    header=['node','result','u','v','w','row_mark','column_mark']
    header.extend(f'{b}_{s}' for b in ('rows','columns') for s in SUMS)
    header.extend(f'{b}_{k}' for b in ('row_triples','column_triples') for k in (14,18,20))
    header.append('determinant')
    header.extend(f'negative_mask_{i}' for i in I)
    payload=''.join(','.join(map(str,row))+'\n' for row in [header]+rows).encode('ascii')
    path=HERE/'lines.csv'
    if args.write:
        path.write_bytes(payload)
    assert payload==path.read_bytes()
    print(path.name,len(payload),'bytes SHA-256',sha256(payload).hexdigest())


if __name__=='__main__':
    main()
