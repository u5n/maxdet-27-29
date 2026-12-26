"""Check the two characteristic polynomials for the 408 supplied examples.

All arithmetic is integral. See README.md for the argument that every
normalized symmetric Solomon realization has one of these two polynomials.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
from sys import argv

S=(18,4,3,3,1)
BLOCK=[j for j,n in enumerate(S) for _ in range(n)]
K=range(29)
V=((-4,0,-6,-6,-18),
   (0,2,-4,-4,4),
   (-1,-3,1,-3,3),
   (-1,-3,-3,1,3),
   (-1,1,1,1,1))
C=((1,1,1,1,1),
   (1,1,1,1,-3),
   (1,1,1,5,1),
   (1,1,5,1,1),
   (1,-3,1,1,1))
SWAP=(0,1,3,2,4)


def mul(p,q):
    terms=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            terms[i+j]+=x*y
    return tuple(terms)


def char(A):
    """Characteristic coefficients in increasing degree by Leibniz expansion."""
    n=len(A)
    answer=(0,)*(n+1)
    for perm in permutations(range(n)):
        parity=sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        terms=((-1)**parity,)
        for i,j in enumerate(perm):
            terms=mul(terms,(-A[i][j],int(i==j)))
        answer=tuple(x+y for x,y in zip(answer,terms))
    return answer


def main(path):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    polynomial=(1280,-108,-72,3,1)
    signs=[]
    for x in [-8,-7,-6,-5,4,5,6,7]:
        value=sum(a*x**j for j,a in enumerate(polynomial))
        assert value
        signs.append(1 if value>0 else -1)
    assert signs==[1,-1,-1,1,1,-1,-1,1]
    cases={1:V,-7:tuple(tuple(row[j] for j in SWAP) for row in V)}
    for tr,W in cases.items():
        eigen=tr+3
        assert char(W)==mul((-eigen,1),polynomial)
        print("Trace",tr,"quotient coefficients",char(W))
    hits=Counter()
    for line in path.read_text().splitlines():
        n,owner,tr,order,multiplicity,*rows=map(int,line.split())
        assert len(rows)==29 and all(0<=row<1<<29 for row in rows)
        X=[[1 if row>>j&1 else -1 for j in K] for row in rows]
        assert all(X[i][j]==X[j][i] for i in K for j in K)
        assert all(row.bit_count()%2==1 for row in rows)
        assert sum(X[i][i] for i in K)==tr
        assert all(sum(X[i][k]*X[k][j] for k in K)==
                   28*(i==j)+C[BLOCK[i]][BLOCK[j]] for i in K for j in K)
        W=cases[tr]
        assert all(sum(X[k][j] for k in K if BLOCK[k]==i)==W[i][BLOCK[j]]
                   for i in range(5) for j in K)
        hits[tr]+=1
    assert hits=={1:398,-7:10}
    print("Square, symmetry, products, quotient action and traces passed",sorted(hits.items()))


if __name__=="__main__":
    main(Path(argv[1]) if len(argv)>1 else Path(__file__).with_name("representatives.txt"))
