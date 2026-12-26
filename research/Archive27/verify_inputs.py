#!/usr/bin/env python3
"""Independent byte-to-record check for Archive27.

Reads actual Lean literals, not generator output. No third-party packages.
The exact Python determinant calculation is an extra diagnostic. The Lean
proof of non-realizability does not assume any of the archived root labels.
"""
import argparse
import ast
from collections import Counter
import csv
import gzip
import hashlib
import itertools
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
REFERENCE = "1c1762511039fb467576433b2abadf800ca6b5ed4f92e80f819ff7b2f772d7dc"
RAW = "3451291736f664de9b745348b6bf17a5077a7382edc8829c8e6a7d5efd5ced37"
RECORD = 198087192576
if not __debug__:
    raise RuntimeError("Do not use Python's -O flag for this verifier")


def lean_rows():
    paths = sorted((HERE / "Data").glob("*.lean"))
    assert [p.stem for p in paths] == [f"P{i:03}" for i in range(81)]
    aggregate = (HERE / "Database.lean").read_text("utf8")
    imports = re.findall(r"^import Archive27\.Data\.(P\d+)$", aggregate, re.M)
    parts = re.findall(r"Data\.part(\d+)", aggregate)
    assert imports == [p.stem for p in paths]
    assert parts == [p.stem[1:] for p in paths]
    for p in paths:
        code = p.read_text("utf8")
        fields = re.findall(r"^def row(\d+) : Row := ⟨(.*)⟩$", code, re.M)
        checks = re.findall(r"^theorem row(\d+)_ok : row(\d+)\.ok = true := by decide \+kernel$",
                            code, re.M)
        seq = re.findall(r"⟨row(\d+), row(\d+)_ok⟩", code)
        assert f"def part{p.stem[1:]} : List Checked := [" in code
        assert seq == checks == [(i, i) for i, _ in fields]
        for i, literal in fields:
            row = ast.literal_eval("(" + literal + ")")
            assert len(row) == 12 and row[0] == int(i)
            yield row


def bareiss(g):
    # Positive leading pivots suffice for the input matrices. Eliminate
    # symmetrically and compare the *unscaled* determinant with 4^26 k^2.
    m = [row[:] for row in g]
    size = len(m)
    previous = 1
    for k in range(size - 1):
        pivot = m[k][k]
        assert pivot > 0
        for i in range(k+1, size):
            for j in range(k+1, i+1):
                val = pivot*m[i][j] - m[i][k]*m[j][k]
                m[i][j], rem = divmod(val, previous)
                assert rem == 0
        previous = pivot
    return m[-1][-1]


def unpack(width, z, n, signed=True):
    offset = (1 << (width-1)) if signed else 0
    assert 0 <= z < 1 << (width*n)
    return [((z >> (width*i)) & ((1 << width)-1)) - offset for i in range(n)]


def matrix(width, z, m):
    values = unpack(width, z, m*m)
    return [values[i:i+m] for i in range(0, m*m, m)]


def winner_check(g, k):
    assert k == RECORD
    # The first case is the literal matrix in Archive27.Witness.winner.
    expected = [[27 if i == j else 3 if i//7 == j//7 else -1
                 for j in range(27)] for i in range(27)]
    assert g == expected
    source = (PROJECT / "supplements/MaxDetLean/Exact/Basics.lean").read_text("utf8")
    bits = ast.literal_eval(re.search(r"def rows27 : Bits := (\[.*\])", source)[1])
    assert len(bits) == 27
    y = [[1 - 2*((b >> ((i+6) % 27)) & 1) for b in bits] for i in range(27)]
    gram = [[sum(a*b for a, b in zip(u, v)) for v in y] for u in y]
    assert gram == g
    print("2761 verified against the raw triangle and the rotated transpose of Exact.rows27.")


def special_check(sizes, c, t, dual):
    # Additional scalar enumeration for the unique inequality certificate,
    # with positive orientation of the fixed coordinate (opposite to Lean).
    m = len(sizes)
    assert sizes[0] == 1 and m == 14
    score = []
    for tail in itertools.product(*(range(-u, u+1, 2) for u in sizes[1:])):
        v = (1,) + tail
        val = sum(v[i]*(c[i][i]*v[i] + 2*sum(c[i][j]*v[j] for j in range(i)))
                  for i in range(m))
        if val == 3*t:
            score.append(sum(dual[i][j]*v[i]*v[j] for i in range(m) for j in range(m)))
    assert len(score) == 212 and min(score) == 0
    print("3198 scalar check profiles=212 min=0 max=" + str(max(score)) + " target=-588")


def check_descriptor(row, i, k, g, stats, detailed):
    index, root, rest, labels, blocks, t, cw, inverse, kind, dual, r, w = row
    assert (index, root) == (i, k)
    sizes = [1, *rest]
    m = len(sizes)
    assert sum(sizes) == 27 and min(sizes) > 0
    q = unpack(5, labels, 27, False)
    assert max(q) < m and [q.count(j) for j in range(m)] == sizes
    b = matrix(4, blocks, m)
    for u in range(27):
        for v in range(27):
            assert 24*(u == v) + b[q[u]][q[v]] == g[u][v], (index, u, v)
    c = matrix(cw, inverse, m)
    assert 0 < t and w >= 15 and w >= r+10
    for a in range(m):
        for e in range(m):
            assert c[a][e] == c[e][a]
            assert 24*c[a][e] + sum(b[a][j]*sizes[j]*c[j][e] for j in range(m)) == t*b[a][e]
    positions = math.prod(u+1 for u in rest)
    assert (index, root, m, kind, positions, r, w) == (*stats[:4], *stats[5:])
    if kind == 0:
        assert dual == 0 and stats[4] == 0
    else:
        d = matrix(6, dual, m)
        target = sum(d[a][e]*(24*sizes[a]*(a == e) + sizes[a]*sizes[e]*b[a][e])
                     for a in range(m) for e in range(m))
        if kind == 1:
            assert target % 31 != 0
        else:
            assert i == 3198 and kind == 2 and target == -588 and stats[4] == 212
            assert sum(abs(d[a][e])*sizes[a]*sizes[e]
                       for a in range(m) for e in range(m)) <= 16384
            if detailed:
                special_check(sizes, c, t, d)
    return positions, kind


def controls(row, i, k, gram, stats):
    # Each mutation must independently fail an input check.
    for field in [0, 1, 3, 4, 7]:
        damaged = list(row)
        damaged[field] ^= 1
        try:
            check_descriptor(damaged, i, k, gram, stats, False)
        except AssertionError:
            continue
        raise RuntimeError(f"mutation of field {field} accepted")
    print("Rejected all 5 damaged-descriptor controls (index, root, labels, B, C).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=PROJECT / "order27.txt.gz")
    parser.add_argument("--skip-scalar-3198", action="store_true")
    args = parser.parse_args()
    compressed = args.archive.read_bytes()
    assert hashlib.sha256(compressed).hexdigest() == REFERENCE
    raw = gzip.decompress(compressed)
    assert hashlib.sha256(raw).hexdigest() == RAW
    print("order27.txt.gz SHA256", REFERENCE)
    print("uncompressed SHA256", RAW)
    lines = raw.splitlines()
    assert len(lines) == 3868
    certs = list(lean_rows())
    assert len(certs) == 3867
    with (HERE / "generation.csv").open() as f:
        table = list(csv.reader(f))[1:]
    assert len(table) == len(certs)
    records = iter(zip(certs, table))
    methods = Counter()
    one_edge = []
    total = 0
    strict = 0
    for i, line in enumerate(lines):
        d, *a = map(int, line.split())
        k = math.isqrt(d)
        assert k*k == d and k >= RECORD and len(a) == 351
        strict += (k > RECORD)
        g = [[27*(x == y) for y in range(27)] for x in range(27)]
        special = []
        for x in range(27):
            for y in range(x):
                z = a[x*(x-1)//2+y]
                g[x][y] = g[y][x] = z
                if z not in (-1, 3):
                    special.append(z)
        if special:
            assert len(special) == 1
            one_edge.append((i, special[0]))
        assert bareiss(g) == d * 4**26
        if i == 2761:
            winner_check(g, k)
            continue
        row, data = next(records)
        stats = tuple(map(int, data))
        if i == 0:
            controls(row, i, k, g, stats)
        pos, method = check_descriptor(row, i, k, g, stats, not args.skip_scalar_3198)
        methods[method] += 1
        total += pos
    assert next(records, None) is None
    assert methods == Counter({0: 1228, 1: 2638, 2: 1})
    assert total == 3030565200 and strict == 3479
    assert Counter(z for _, z in one_edge) == Counter({-5: 10, 7: 1})
    print("One exceptional edge (zero-based index, actual value)", one_edge)
    print("3868/3868 triangles and scaled determinant labels verified, strict=3479 equality=389.")
    print("Excluded-record descriptors=3867", dict(sorted(methods.items())), "grid positions", total)
    print("Source comparison passed. This is external to Lean and does not establish coverage.")


if __name__ == "__main__":
    main()
