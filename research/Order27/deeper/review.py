#!/usr/bin/env python3
"""Independent terminal checks. Uses only the Python standard library.

This is a second test of supplied witnesses. It does not enumerate any
pruned subtrees, rerun Lean or assume a global archive classification.
"""
import csv
from fractions import Fraction
from hashlib import sha256
import gzip
from itertools import combinations
from math import isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")

BASE = Path(__file__).resolve().parent
R = 198087192576
N = 27
I = range(N)
DIGITS = {'x': -5, '0': -1, '1': 3, '2': 7}


def read(name):
    with (BASE / (name + '.tsv')).open() as f:
        return list(csv.DictReader(f, delimiter='\t'))


def matrix(items):
    assert len(items) == 351
    G = [[27] * N for _ in I]
    for j in I:
        for i in range(j):
            G[i][j] = G[j][i] = items[(j*(j-1))//2 + i]
    return G


def archive():
    path = BASE.parents[2] / 'order27.txt.gz'
    assert sha256(path.read_bytes()).hexdigest() == (
        '1c1762511039fb467576433b2abadf800ca6b5ed4f92e80f819ff7b2f772d7dc')
    data = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            x, *terms = map(int, line.split())
            root = isqrt(x)
            assert root**2 == x
            data.append((root, matrix(terms)))
    assert len(data) == 3868
    return data


def decompose(G):
    """Rational elimination in reversed order, with no fraction-free code."""
    A = [list(map(Fraction, row[::-1])) for row in G[::-1]]
    diag = []
    for k in I:
        d = A[k][k]
        assert d > 0
        diag.append(d)
        for i in range(k+1, N):
            mult = A[k][i] / d
            if mult:
                for j in range(i, N):
                    A[i][j] -= mult * A[k][j]
    return diag


def obstruction(diag, p):
    assert p > 2 and all(p % n for n in range(2, isqrt(p)+1))
    residues = {a*a % p for a in range(1, p)}
    total = 0
    for d in diag:
        a, b = d.numerator, d.denominator
        v = 0
        while a % p == 0:
            a //= p
            v += 1
        while b % p == 0:
            b //= p
            v -= 1
        if v % 2:
            square = a*pow(b, -1, p) % p in residues
            total += (1 if square else -1) if p % 4 == 3 else int(not square)
    return total % (4 if p % 4 == 3 else 2) != 0


def permutes(G, H, indices):
    assert sorted(indices) == list(I)
    assert all(G[i] == [H[indices[i]][j] for j in indices] for i in I)


def test_destination(G, diag, label, data):
    k = int(label['k'])
    assert k >= R and prod(diag) == 4**26 * k*k
    entry, *indices = map(int, label['witness'].split())
    if label['obstruction'] == 'prime':
        assert not indices and obstruction(diag, entry)
        return
    assert label['obstruction'] in ('winner', 'archive')
    assert (entry == 2761) == (label['obstruction'] == 'winner')
    assert 0 <= entry < len(data)
    index_k, H = data[entry]
    assert index_k == k
    permutes(G, H, indices)


def deletions(G, d):
    """Check deletion witnesses and all strictly smaller alternatives."""
    bad = [(i, j) for i, j in combinations(I, 2) if G[i][j] not in (-1, 3)]
    closed = [sum(1 << j for j in I if j == i or G[i][j] == 3) for i in I]

    def legal(drop):
        if any(i not in drop and j not in drop for i, j in bad):
            return False
        left = (1 << N) - 1 - sum(1 << i for i in drop)
        while left:
            i = (left & -left).bit_length()-1
            cell = closed[i] & left
            scan = cell & ~(1 << i)
            while scan:
                j = (scan & -scan).bit_length()-1
                if closed[j] & left != cell:
                    return False
                scan &= scan-1
            left ^= cell
        return True

    assert legal(tuple(range(N-d, N)))
    assert not any(legal(drop) for drop in combinations(I, d-1))


def cog(G, vertices):
    """Recover components and complement components directly from the matrix."""
    if len(vertices) == 1:
        return 1, 1
    for joint in (False, True):
        unseen = set(vertices)
        pieces = []
        while unseen:
            v = unseen.pop()
            comp, todo = {v}, [v]
            while todo:
                k = todo.pop()
                new = {j for j in unseen if (G[k][j] == 3) != joint}
                unseen -= new
                comp |= new
                todo.extend(new)
            pieces.append(comp)
        if len(pieces) > 1:
            w, c = zip(*(cog(G, block) for block in pieces))
            return (sum(w), max(sum(w), max(c))) if joint else (max(w), sum(c))
    raise ValueError("induced P4 remains")


def cog_distance(G, tag):
    marked = [(i, j, G[i][j]) for i, j in combinations(I, 2) if G[i][j] not in (-1, 3)]
    ordinary = cog(G, I)[1]
    if tag == 0:
        assert not marked
        return N-ordinary
    (i, j, value), = marked
    assert tag == value
    return N - max(cog(G, set(I) - {v})[1] for v in (i, j))


def check_matching(G, d):
    """Recover the missing matching and check the rank-one formula."""
    remaining, pieces = set(I), []
    while remaining:
        first = remaining.pop()
        todo, block = [first], {first}
        while todo:
            v = todo.pop()
            group = {j for j in remaining if G[v][j] == 3}
            remaining -= group
            todo.extend(group)
            block |= group
        missing = [sum(G[i][j] == -1 for j in block) for i in block]
        assert max(missing) <= 1 and sum(missing) % 2 == 0
        pieces.append((len(block), sum(missing)//2))
    expected = [(4, 0)]*3 + [(5, 0)]*3
    for j in (0, 1, 2, 0, 1, 2, 3, 4, 5, 3)[:d]:
        l, m = expected[j]
        expected[j] = l, m+1
    assert sorted(expected) == sorted(pieces)
    r = [Fraction(5*l+2*m, 120) for l, m in pieces]
    factor = prod(1+4*x for x in r) * (1-sum(x/(1+4*x) for x in r))
    return 24**(27-2*d) * 560**d * factor


def main():
    data = archive()
    previous = set()
    for row in read('repetitions'):
        i, j, k = (int(row[f]) for f in ('index', 'earlier', 'k'))
        assert 0 <= j < i and i not in previous and data[i][0] == data[j][0] == k
        permutes(data[i][1], data[j][1], list(map(int, row['permutation'].split())))
        previous.add(i)
    assert len(previous) == 99
    print("verified 99 earlier archive permutations", flush=True)

    labels, matrices = read('coverage'), read('triangles')
    assert len(labels) == len(matrices) == 1942
    for row, mat in zip(labels, matrices):
        assert all(row[f] == mat[f] for f in ('scan', 'serial'))
        vals = [DIGITS[ch] for ch in mat['triangle']]
        assert sha256(' '.join(map(str, vals)).encode()).hexdigest() == row['matrix_SHA256']
        d = int(row['scan'][-1])
        assert d in (2, 3)
        assert sum(x not in (-1, 3) for x in vals) == int(row['scan'] == 'exceptional2')
        if d == 3:
            assert int(row['k'])**2 >= 40473741836494213632000
        G = matrix(vals)
        deletions(G, d)
        test_destination(G, decompose(G), row, data)
    print("verified 1942 deletion certificates", flush=True)

    rows = read('cograph-squares')
    assert len(rows) == 564
    for row in rows:
        G = matrix([DIGITS[ch] for ch in row['triangle']])
        assert cog_distance(G, int(row['kind'])) == int(row['d'])
        test_destination(G, decompose(G), row, data)
    print("verified 564 cograph certificates", flush=True)

    rows = read('cograph-maxima')
    assert len(rows) == 11
    for d, row in enumerate(rows):
        G = matrix([DIGITS[ch] for ch in row['triangle']])
        assert d == int(row['d']) == cog_distance(G, 0)
        assert prod(decompose(G)) == check_matching(G, d) == 4**26 * int(row['maximum'])
    print("verified 11 ordinary cograph representatives, their matching shapes and formulas")
    print("All independent terminal checks passed. No coverage assertion is tested here.")


if __name__ == "__main__":
    main()

