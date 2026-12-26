#!/usr/bin/env python3
"""Produce the four extra inequality certificates using exact arithmetic.

The fixed integer vectors originated from linear programming, with objective
(29, lower triangle of T), profile constraints (1, lower triangle of ssᵀ)
having nonnegative value, and coefficient bounds [-1,1]. Multiply a solution
by the reported denominator, round to the nearest integer, then subtract the
smallest rounded profile value from the constant term. The resulting vectors
below remove any dependency on the solver and its handling of ties.
"""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
import itertools
import math
from pathlib import Path

from prepare import code, pack
from verify_inputs import bareiss

HERE = Path(__file__).resolve().parent
# scan position, global index, denominator, target, [constant, lower triangle]
DATA = [
    (316, 856494, 10, -748, [7, 1, -3, 2, -1, -1, 10, -5, -4, -6, 2, -3, -5, -10, 6, -10, 1, 6, -10, 10, -2, -10, -5, -10, -6, -10, 9, 0, -10, 10, 5, 7, 6, 10, 10, 5, -10, -4, -5, 10, 6, 2, 2, -3, -8, -10, -8, 5, 10, -7, -10, 10, -10, 0, 10, -10]),
    (317, 865387, 3, -18, [9, 1, -1, 0, 0, -2, 3, -3, -1, -3, -2, -1, -2, -2, -2, -3, -3, 1, -3, 0, -3, -3, 3, 3, 3, 2, 3, 1, -3, 0, 2, -3, -1, -2, 3, 3, -3, -2, -1, 3, -3, 1, 0, -3, 3, -3]),
    (1576, 864752, 5, -644, [-7, -1, -2, 1, -4, -4, 5, -4, -4, -5, 5, -4, -5, -5, -5, -5, -3, -4, -3, -3, -5, -5]),
    (1577, 866461, 2, -58, [-3, 0, -1, 1, -2, -1, 2, -2, -2, -2, -2, -2, 0, 0, 2, -2, -2, 0, -2, 2, -2, -1]),
]

TWO = [808841, 858226]


def inverse_score(b, sizes):
    m = len(sizes)
    a = [[Fraction(28*(i == j)+b[i][j]*sizes[j]) for j in range(m)] +
         [Fraction(u) for u in b[i]] for i in range(m)]
    for i in range(m):
        row = next(j for j in range(i, m) if a[j][i])
        a[i], a[row] = a[row], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(m):
            if j != i:
                a[j] = [y-x*a[j][i] for x, y in zip(a[i], a[j])]
    t = math.lcm(*(x.denominator for row in a for x in row[m:]))
    c = [[int(t*x) for x in row[m:]] for row in a]
    for i in range(m):
        for j in range(m):
            assert c[i][j] == c[j][i]
            assert 28*c[i][j]+sum(b[i][h]*sizes[h]*c[h][j] for h in range(m)) == t*b[i][j]
    return t, c


def separate(points, target):
    basis = {}
    for v in points + [target]:
        data = [x % 31 for x in v]
        for j in range(len(data)):
            value = data[j]
            if value and j in basis:
                data = [(y-value*x) % 31 for x, y in zip(basis[j], data)]
            elif value:
                if v is target:
                    dual = [int(i == j) for i in range(len(data))]
                    for i in reversed(sorted(basis)):
                        dual[i] = -sum(x*y for x, y in zip(basis[i], dual)) % 31
                    return dual
                basis[j] = [(x*pow(value, -1, 31)) % 31 for x in data]
                break
    raise ValueError("target is in the span")


def one(index, line, coeffs=None, expected=None):
    d, *entries = map(int, line.split())
    k = math.isqrt(d)
    assert k*k == d and k > 4429211904320
    g = [[29*(i == j) for j in range(29)] for i in range(29)]
    for i in range(29):
        for j in range(i):
            g[i][j] = g[j][i] = entries[i*(i-1)//2+j]
    assert bareiss(g) == d * 4**28
    rows = [tuple(x-28*(i == j) for j, x in enumerate(row)) for i, row in enumerate(g)]
    classes = list(Counter(rows))
    m = len(classes)
    pos = next(i for i in range(m) if rows.count(classes[i]) == 1)
    classes[-1], classes[pos] = classes[pos], classes[-1]
    sizes = [rows.count(r) for r in classes]
    b = [[u[rows.index(v)] for v in classes] for u in classes]
    t, c = inverse_score(b, sizes)
    ij = [(i,j) for i in range(m) for j in range(i+1)]
    target = [28*sizes[i]*(i == j)+sizes[i]*sizes[j]*b[i][j] for i, j in ij]
    pts = []
    for prefix in itertools.product(*(range(-s,s+1,2) for s in sizes[:-1])):
        v = prefix+(1,)
        value = sum((1 if i == j else 2)*c[i][j]*v[i]*v[j] for i, j in ij)
        if value == t:
            pts.append([v[i]*v[j] for i, j in ij])
    if coeffs is None:
        f = separate(pts,target)
        kind = 1
    else:
        f = coeffs[1:]
        f[-1] += coeffs[0]
        kind = 2
    assert len(f) == len(ij)
    score = lambda v: sum(x*y for x,y in zip(f,v))
    if kind == 2:
        assert score(target) == expected and expected < 0
        assert min(map(score,pts)) == 0
        assert sum(abs(z)*sizes[i]*sizes[j] for (i,j),z in zip(ij,f)) <= 16384
    else:
        assert score(target) % 31 and all(score(v) % 31 == 0 for v in pts)
    dual = [[0]*m for _ in range(m)]
    for (i,j), z in zip(ij,f):
        dual[i][j] = z
    r = (t+sum(abs(c[i][j])*sizes[i]*sizes[j] for i in range(m) for j in range(m))).bit_length()
    cw = max(abs(y).bit_length() for x in c for y in x)+1
    order = [m-1, *range(m-1)]
    labels = [order.index(classes.index(row)) for row in rows]
    assert all(g[u][v] == 28*(u == v) + b[order[labels[u]]][order[labels[v]]]
               for u in range(29) for v in range(29))
    flatten = lambda a: [a[i][j] for i in order for j in order]
    print(f"index={index} k={k} m={m} t={t} kind={kind} profiles={len(pts)} target={score(target)}")
    return (index,k,sizes[0],sizes[1:-1],pack(labels,5),pack(flatten(b),5,True),28,t,cw,
            pack(flatten(c),cw,True),kind,pack(flatten(dual),6,True),r,max(r+10,25),False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate ExtraData.lean")
    parser.add_argument("--archive", type=Path, default=HERE.parents[1]/"order29.txt.gz")
    args = parser.parse_args()
    ids = {record[1] for record in DATA} | set(TWO)
    lines = {}
    with gzip.open(args.archive,"rb") as f:
        for i, line in enumerate(f):
            if i in ids:
                lines[i] = line
                if len(lines) == 6:
                    break
    assert len(lines) == 6
    selected = {int(s.split(",")[0]) for s in (HERE/"selection.csv").read_text().splitlines()[1:]}
    assert not ids.intersection(selected)
    four = [one(i,lines[i],c,value) for _,i,_,value,c in DATA]
    two = [one(i,lines[i]) for i in TWO]
    text = """import Archive29.Kernel

-- Generated from the six indicated zero-based global indices by extras.py.
namespace Archive29

def four : List Row := [
  """ + ",\n  ".join(map(code,four)) + """]

def two : List Row := [
  """ + ",\n  ".join(map(code,two)) + """]

end Archive29
"""
    dest = HERE/"ExtraData.lean"
    if args.write:
        dest.write_text(text, encoding="utf8")
    else:
        assert dest.read_text("utf8") == text
        print("All six extra Lean records match the independently computed data.")


if __name__ == "__main__":
    main()
