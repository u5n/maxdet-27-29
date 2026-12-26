#!/usr/bin/env python3
"""Order 27, P4-free 3-graphs. External exact enumeration, outside Lean.

Run with assertions enabled. See COGRAPHS.md for coverage and notation.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path

from frontier import R, bareiss, depth
from verify import setup, table
from cover import iso, key, obstruction

if not __debug__:
    raise RuntimeError("assertions required")

N = 27
CUT = R**2
LEAF = (2, ())
ROOT = (4, 1)


def envelope(lines, primal):
    """Keep every line x - t*y maximal somewhere in its relevant domain.

    Primal: t >= 1/4 where x-t*y >= 0. Dual: 0 <= t <= 4.
    Intersect the pairwise inequalities by exact rational comparison.
    """
    keep = []
    for x, y in sorted(lines, reverse=True):
        assert x > 0 and y > 0
        a, b = (1, 4) if primal else (0, 1)
        c, h = (x, y) if primal else (4, 1)
        assert a*h <= b*c
        for d, s in lines:
            F, E = x-d, y-s
            if E > 0:
                if F*b < a*E:
                    break
                if F*h < c*E:
                    c, h = F, E
            elif E < 0:
                if -F*h > c*(-E):
                    break
                if -F*b > a*(-E):
                    a, b = -F, -E
            elif F < 0:
                break
        else:
            keep.append((x, y))
    return keep


def union(x, y):
    a, b = x
    c, d = y
    return a*c, a*d + b*c


def merge(x, y):
    """A union and, when positive definite, a complete join."""
    m, n = union(x, y)
    v = x[1]*y[1]
    yield m, n, 0
    if m > v:
        yield m-v, n-2*v, 1


def bounds():
    """Primal supports P and two families of dual bounds Q and Z."""
    P = [[(1, 0)], [(7, 1)]]
    Q = [[] for _ in range(N+1)]
    Z = [[] for _ in range(N+1)]
    Q[N] = [ROOT]
    for n in range(2, N+1):
        choices = {(d, s) for i in range(1, n//2+1)
                   for x in P[i] for y in P[n-i] for d, s, _ in merge(x, y)
                   if 4*d > s}
        P.append(envelope(choices, True))
    for n in range(N-1, 0, -1):
        free, must_join = set(), set()
        for i in range(1, N+1-n):
            for a, b in Q[n+i]:
                for d, s in P[i]:
                    c = a*d - b*s
                    if c > 0:
                        joint = (c, b*d + s*(a-2*b))
                        free.update(((c, b*d), joint))
                        must_join.add(joint)
            for a, b in Z[n+i]:
                for d, s in P[i]:
                    c = a*d - b*s
                    if c > 0:
                        must_join.add((c, b*d))
        Q[n] = envelope(free, False)
        Z[n] = envelope(must_join, False)
        assert all(4*b >= a for a, b in Q[n] + Z[n])
    return P, Q, Z


def node(x, y, kind):
    """Flatten associative operations and forget child order."""
    left = x[1] if x[0] == kind else (x,)
    right = y[1] if y[0] == kind else (y,)
    return kind, tuple(sorted(left + right))


def components(P, Q, Z):
    def fits(lines, d, s):
        return any(a*d - b*s >= CUT for a, b in lines)

    inside = [{}, {LEAF: (7, 1)}]
    final = [{}, {LEAF: (7, 1)}]
    print("size, primal lines, dual lines, join-required lines, inside trees, component trees")
    for n in range(2, N+1):
        out, connected = {}, {}
        for i in range(1, n//2+1):
            j = n-i
            for x, left in inside[i].items():
                for y, right in inside[j].items():
                    if i == j and x > y:
                        continue
                    for d, s, kind in merge(left, right):
                        if kind and fits(Q[n], d, s):
                            t = node(x, y, kind)
                            assert connected.setdefault(t, (d, s)) == (d, s)
                        if fits(Z[n], d, s):
                            t = node(x, y, kind)
                            assert out.setdefault(t, (d, s)) == (d, s)
        print(n, len(P[n]), len(Q[n]), len(Z[n]), len(out), len(connected), flush=True)
        inside.append(out)
        final.append(connected)
    return inside, final


def make(trees, n):
    """The ordinary A = 7I + adjacency matrix."""
    A = [[7 if i == j else 0 for j in range(n)] for i in range(n)]

    def expand(t, i):
        kind, children = t
        if kind == 2:
            assert t == LEAF
            return i+1
        j = i
        for child in children:
            h = expand(child, j)
            if kind:
                for x in range(i, j):
                    for y in range(j, h):
                        A[x][y] = A[y][x] = 1
            j = h
        return j

    assert expand((0, trees), 0) == n
    return A


def gram(trees, mark=None):
    A = make(trees, N)
    if mark is not None:
        i, j, t = mark
        assert i != j and A[i][j] == 0 and t in (-1, 2)
        A[i][j] = A[j][i] = t
    return [[4*x-1 for x in row] for row in A]


def triangular(G):
    """One character per strict lower triangle entry."""
    alphabet = {-5: 'x', -1: '0', 3: '1', 7: '2'}
    return ''.join(alphabet[G[i][j]] for i in range(N) for j in range(i))


@lru_cache(None)
def largest(tree):
    """Largest clique and largest induced union of cliques."""
    kind, children = tree
    if kind == 2:
        return 1, 1
    values = [largest(child) for child in children]
    cliques, clusters = zip(*values)
    if kind == 0:
        return max(cliques), sum(clusters)
    return sum(cliques), max(sum(cliques), max(clusters))


def adjugate(A, d, s):
    n = len(A)
    B = [row + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    u = 1
    for k in range(n):
        v = B[k][k]
        assert v > 0
        for i in range(n):
            if i == k:
                continue
            r = B[i][k]
            for j in range(2*n):
                t, rem = divmod(v*B[i][j] - r*B[k][j], u)
                assert rem == 0
                B[i][j] = t
        u = v
    C = [row[n:] for row in B]
    assert u == d and sum(map(sum, C)) == s
    assert all(sum(A[i][k]*C[k][j] for k in range(n)) == d*(i == j)
               for i in range(n) for j in range(n))
    return C


def decorated(P, connected):
    """Change a single nonedge, internal or across two components."""
    def possible(n, d, s):
        return (n <= N and d > 0 and 4*d > s and
                any((4*d-s)*x - d*y >= CUT for x, y in P[N-n]))

    pieces = []
    for n, rows in enumerate(connected):
        for tr, (d, s) in rows.items():
            if possible(n, d, s):
                A = make((tr,), n)
                B = adjugate(A, d, s)
                pieces.append((n, tr, d, s, A, B, list(map(sum, B))))

    counts = Counter()

    def trial(n, D, S, trees, i, j, a, b, c, u, v):
        for t in (-1, 2):
            counts['tested'] += 1
            d, r = divmod((D+t*c)**2 - t*t*a*b, D)
            assert r == 0
            s, r = divmod(d*S*D - 2*t*(D+t*c)*u*v + t*t*(a*v*v+b*u*u), D*D)
            assert r == 0
            if possible(n, d, s):
                counts[4*t-1] += 1
                yield n, d, s, trees, (i, j, t)

    for z, (n, tr, d, s, A, B, w) in enumerate(pieces):
        for i in range(n):
            for j in range(i):
                if A[i][j] == 0:
                    yield from trial(n, d, s, (tr,), i, j, B[i][i], B[j][j],
                                     B[i][j], w[i], w[j])
        for m, tr2, h, t, _, C, v in pieces[:z+1]:
            D, S = union((d, s), (h, t))
            if not possible(n+m, D, S):
                continue
            for i in range(n):
                for j in range(m):
                    yield from trial(n+m, D, S, (tr, tr2), i, n+j, B[i][i]*h,
                                     C[j][j]*d, 0, w[i]*h, v[j]*d)
    print("exceptional pair placements and retained seeds", dict(counts), flush=True)


def sweep(P, connected):
    """Enumerate unordered collections of actual connected trees."""
    best = [envelope(set(cs.values()), True) for cs in connected]
    choices = [sorted(cs.items()) for cs in connected]
    counts, histogram, maxima, squares = Counter(), Counter(), {}, []

    def partitions(n, limit=N):
        if n == 0:
            yield ()
            return
        for a in range(1, min(n, limit)+1):
            if connected[a]:
                for rest in partitions(n-a, a):
                    yield (a,) + rest

    @lru_cache(None)
    def suffix(L):
        if not L:
            return [(1, 0)]
        if len(L) == 1:
            return best[L[0]]
        candidates = {union(x, y) for x in best[L[0]] for y in suffix(L[1:])}
        return envelope({(a, b) for a, b in candidates if 4*a > b}, True)

    @lru_cache(None)
    def tails(n):
        return [(L, suffix(L)) for L in partitions(n)]

    def walk(L, D, S, tr, first, mark, lost):
        if not L:
            counts['large'] += 1
            val = 4*D - S
            assert val >= CUT
            if mark is None:
                histogram[lost] += 1
                if lost not in maxima or maxima[lost][0] < val:
                    maxima[lost] = (val, 1, tr)
                elif maxima[lost][0] == val:
                    maxima[lost] = (val, maxima[lost][1]+1, tr)
            k = isqrt(val)
            if k*k == val:
                counts['square'] += 1
                squares.append((k, tr, mark))
            return
        n, V = L[0], L[1:]
        lines = suffix(V)
        for j in range(first, len(choices[n])):
            tr2, pair = choices[n][j]
            x, y = union((D, S), pair)
            counts['trials'] += 1
            if not any((4*x-y)*a - x*b >= CUT for a, b in lines):
                continue
            walk(V, x, y, tr+(tr2,), j if V and V[0] == n else 0,
                 mark, lost+n-largest(tr2)[1])

    def start(n, d, s, trees, mark):
        for L, lines in tails(N-n):
            counts['partitions'] += 1
            if not any((4*d-s)*a - d*b >= CUT for a, b in lines):
                continue
            counts['active'] += 1
            walk(L, d, s, trees, 0, mark, 0)

    start(0, 1, 0, (), None)
    print("ordinary", dict(counts), flush=True)
    assert counts['large'] == 1682319 and counts['square'] == 329
    counts.clear()
    for seed in decorated(P, connected):
        start(*seed)
    print("exceptional", dict(counts), flush=True)
    assert counts['large'] == 995512 and counts['square'] == 235
    return histogram, maxima, squares


def check_small(inside):
    """Independent test on all labeled simple graphs on 6 vertices."""
    n = 6
    pairs = list(combinations(range(n), 2))
    quadruples = list(combinations(range(n), 4))
    seen = set()

    def recover(A, V):
        if len(V) == 1:
            return LEAF
        for kind in (0, 1):
            pieces = []
            remain = set(V)
            while remain:
                part = {remain.pop()}
                front = list(part)
                while front:
                    v = front.pop()
                    linked = {j for j in remain if A[v][j] != kind}
                    part.update(linked)
                    remain.difference_update(linked)
                    front.extend(linked)
                pieces.append(part)
            if len(pieces) > 1:
                return kind, tuple(sorted(recover(A, V) for V in pieces))
        raise AssertionError("missing decomposition")

    for bits in range(1 << len(pairs)):
        A = [[7*int(i == j) for j in range(n)] for i in range(n)]
        for r, (i, j) in enumerate(pairs):
            A[i][j] = A[j][i] = bits >> r & 1
        if any(sorted(sum(A[v][w] for w in V if v != w) for v in V)
               == [1, 1, 2, 2] for V in quadruples):
            continue
        tr = recover(A, range(n))
        seen.add(tr)
        d, s = inside[n][tr]
        assert bareiss(A) == d
        assert bareiss([[4*x-1 for x in row] for row in A]) == 4**(n-1)*(4*d-s)
    assert seen == set(inside[n]) and len(seen) == 66
    print("six-vertex check", 1 << len(pairs), "labeled graphs,", len(seen), "cotrees", flush=True)


def report(histogram, maxima, squares, emit):
    archive, buckets = setup()
    leaders = ["d\tordinary_count\tmaximum\tmultiplicity\ttriangle"]
    witnesses = ["kind\td\tk\ttriangle\tobstruction\twitness"]
    target = Counter()
    for d in sorted(histogram):
        val, count, trees = maxima[d]
        G = gram(trees)
        assert bareiss(G) == 4**26 * val and depth(G) == d
        print("ordinary layer", d, histogram[d], val, count, flush=True)
        leaders.append(f"{d}\t{histogram[d]}\t{val}\t{count}\t{triangular(G)}")
    table("cograph-maxima.tsv", leaders, emit)

    for k, trees, mark in squares:
        G = gram(trees, mark)
        assert bareiss(G) == 4**26 * k*k
        d = depth(G)
        tag = 4*mark[2]-1 if mark is not None else 0
        if not mark:
            assert d == N - sum(largest(t)[1] for t in trees)
        else:
            assert d > 0
        for i in buckets.get((k, key(G)), ()):
            perm = iso(G, archive[i][1])
            if perm is not None:
                label = "winner" if i == 2761 else "archive"
                proof = str(i) + ' ' + ' '.join(map(str, perm))
                if label == "winner":
                    assert not mark and d == 0 and k == R
                break
        else:
            prime = obstruction(G)
            assert prime > 2
            label, proof = "prime", str(prime)
        target[tag, label] += 1
        witnesses.append(f"{tag}\t{d}\t{k}\t{triangular(G)}\t{label}\t{proof}")

    print("square destinations", sorted(target.items()), flush=True)
    assert target[0, "winner"] == 1
    table("cograph-squares.tsv", witnesses, emit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=Path,
                        help="write tables into a new directory")
    args = parser.parse_args()
    if args.emit:
        args.emit.mkdir()
    P, Q, Z = bounds()
    inside, connected = components(P, Q, Z)
    check_small(inside)
    report(*sweep(P, connected), args.emit)
    print("All external cograph checks passed. This script invokes no Lean process.")


if __name__ == "__main__":
    main()

