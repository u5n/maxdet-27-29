"""Explicit order-28 inputs for the two equality types at shifted rank <= 4."""
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path
import ast
import re
from profiles import TARGET, canonical, det, rank

HULL = Path(__file__).resolve().parent.parent/'Panel26/Hull'


def williamson():
    # Seven-by-seven symmetric circulants, with the displayed initial rows.
    blocks = [(1,-1,-1,-1,-1,-1,-1),(1,-1,-1,1,1,-1,-1),
              (1,-1,1,-1,-1,1,-1),(1,1,-1,-1,-1,-1,1)]
    H = []
    for t in ((1,2,3,4),(-2,1,-4,3),(-3,4,1,-2),(-4,-3,2,1)):
        for i in range(7):
            H.append([(-1 if k<0 else 1)*blocks[abs(k)-1][(j-i)%7]
                      for k in t for j in range(7)])
    return H


def paley():
    lib = run_path(str(HULL/'attain.py'))
    square,sub = lib['square'],lib['sub']
    squares = {square(i) for i in range(1,27)}
    return [[1]*28]+[[1]+[1 if sub(i,j) in squares else -1 for j in range(27)]
                    for i in range(27)]


def dot(v,w):
    return sum(a*b for a,b in zip(v,w))


def marked(H,triple):
    assert len(H)==28 and all(len(x)==28 and all(abs(v)==1 for v in x) for x in H)
    assert all(dot(v,w)==0 for v,w in combinations(H,2))
    R = [prod(row[j] for j in triple) for row in H]
    cols = [[a*r for a,r in zip(col,R)] for j,col in enumerate(zip(*H)) if j not in triple]
    cols = [[-v for v in row] if sum(row)>0 else row for row in cols]
    heavy = [c for c in cols if sum(c)==-12]
    light = [c for c in cols if sum(c)==-4]
    assert (len(light),len(heavy))==(22,3)
    tags = [t for t in product([-1,1],repeat=3) if prod(t)==1]
    Y = []
    for row,v,a in zip(H,R,zip(*light,*heavy)):
        tag = tags.index(tuple(row[j]*v for j in triple))
        Y.append(list(a[:22])+[2*int(j==tag)-1 for j in range(4)]+list(a[22:]))
    Y.append([1]*22+[-1]*4+[1]*3)
    return Y


def shifted(Y):
    return [tuple(dot(v,w)-(28 if i==j else 0) for i,v in enumerate(Y))
            for j,w in enumerate(Y)]


def audit(Y,data):
    T = list(zip(*Y))
    assert all(prod(v)==1 for v in Y+T)
    assert det(Y)**2==TARGET
    A,B = shifted(Y),shifted(T)
    assert rank(A)==rank(B)==3
    return data.index(canonical(A)),data.index(canonical(B))


def verify(data):
    for name,H,shape in [('Williamson',williamson(),(10,24)),('Paley',paley(),(21,24))]:
        Y = marked(H,(0,1,2))
        pair = audit(Y,data)
        assert pair==shape
        print(name,'pair',pair,'shifted rank 3','absolute determinant',abs(det(Y)))
        print(name,'negative-sign masks',[sum(1<<i for i,x in enumerate(row) if x<0)
                                          for row in Y])
    src = (HULL/'Attain.lean').read_text(encoding='utf8')
    bits = ast.literal_eval(re.search(r'bits : Bits := (\[.*?\])',src)[1])
    X = [[1-2*((n>>j)&1) for j in range(29)] for n in bits]
    R = [prod(x) for x in X]
    C = [prod(x) for x in zip(*X)]
    normal = [[a*b*c*prod(R) for c,a in zip(C,row)] for row,b in zip(X,R)]
    pair = audit(normal,data)
    assert pair==(21,24)
    print('Panel26.Hull.Attain after normalization',pair)
