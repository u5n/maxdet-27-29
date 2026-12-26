"""Two explicit pairs with fixed Grams at the minimum cross-class distance."""
from itertools import combinations
from math import prod
from pathlib import Path
from sys import argv
from representative import bareiss,construct,DET

HERE=Path(__file__).resolve().parent
ROWS=((7,22),(8,25),(9,24),(10,27),(11,23),(12,26),(13,21),(15,19))
COLUMNS={
    10:((0,20),(1,19),(5,14),(4,17),(2,7),(8,15),(3,11),(10,12)),
    21:((0,20),(1,19),(5,14),(4,17),(2,6),(7,15),(3,11),(9,12)),
}


def vectors(X):
    return [sum((x<0)<<j for j,x in enumerate(row)) for row in X]


def gram(X):
    V=vectors(X)
    return [[29-2*(a^b).bit_count() for b in V] for a in V]


def classes(G):
    return sorted(set(tuple(a-28*(i==j) for j,a in enumerate(row))
                      for i,row in enumerate(G)))


def invariant(X):
    V=vectors(X)
    return sum(abs(29-2*(a^b^c^d).bit_count())==1 for a,b,c,d in combinations(V,4))


def score(X):
    return invariant(X)+invariant(zip(*X))


def check(A,B,tag):
    assert sum(x!=y for r,s in zip(A,B) for x,y in zip(r,s))==32
    for U in (A,B):
        assert len(U)==29 and all(len(r)==29 and all(abs(x)==1 for x in r) for r in U)
        assert abs(bareiss(U))==DET
        assert all(prod(r)==1 for r in U) and all(prod(c)==1 for c in zip(*U))
    assert gram(A)==gram(B)
    assert gram(zip(*A))==gram(zip(*B))
    assert len(classes(gram(A)))==4 and len(classes(gram(zip(*A))))==3
    assert [sum(r) for r in A].count(-7)==(18 if tag==10 else 21)
    a,b=score(A),score(B)
    assert a!=b
    print("Type",tag,"distance 32, both Grams fixed, absolute determinant",DET,
          "HT invariants",a,b)


def display(A):
    return ''.join(''.join('+' if x==1 else '-' for x in row)+'\n' for row in A)


def verify(lines):
    rows=[[{'+':1,'-':-1}[x] for x in line.strip()]
          for line in lines.splitlines() if line.strip() and not line.startswith('#')]
    assert len(rows)==4*29
    check(rows[:29],rows[29:58],10)
    check(rows[58:87],rows[87:],21)


def generate():
    H=tuple(map(int,(HERE/'columns.txt').read_text().splitlines()[100].split()))
    data=''
    for tag,k in ((10,14),(21,8)):
        A,t=construct(H,(4,6,k))
        assert t==tag
        B=[r[:] for r in A]
        for R,C in zip(ROWS,COLUMNS[tag]):
            for i in R:
                for j in C:
                    B[i][j]*=-1
        data+=f'# Type {tag} A\n'+display(A)+f'# Type {tag} B\n'+display(B)
    return data


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    if '--write' in argv:
        (HERE/'pairs.txt').write_text(generate())
    data=(HERE/'pairs.txt').read_text()
    verify(data)
    if '--from-source' in argv:
        assert data==generate()
        print("Both pairs agree with the construction from catalogue base 100")
