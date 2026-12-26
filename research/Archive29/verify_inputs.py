#!/usr/bin/env python3
"""Compare the 1,988 selected Lean records with order29.txt.gz.

Indices are global, zero-based, in the raw byte order.  No assumption about
how the subset was selected is needed.  This external comparison and the
independent Bareiss check are distinct from Lean's exclusion proof.
"""
import argparse
import ast
from collections import Counter
import csv
import gzip
import hashlib
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
REFERENCE = "75729e7c87c2594e5459cdeec1a988f7703280b6bdf441ca69849b227fe2949f"
RECORD = 4429211904320
if not __debug__:
    raise RuntimeError("Do not use Python's -O flag for this verifier")


def lean_rows():
    paths = sorted((HERE / "Data").glob("*.lean"))
    assert [p.stem for p in paths] == [f"P{i:03}" for i in range(42)]
    aggregate = (HERE / "Database.lean").read_text("utf8")
    imports = re.findall(r"^import Archive29\.Data\.(P\d+)$", aggregate, re.M)
    parts = re.findall(r"Data\.part(\d+)", aggregate)
    assert imports == [p.stem for p in paths]
    assert parts == [p.stem[1:] for p in paths]
    for p in paths:
        code = p.read_text("utf8")
        fields = re.findall(r"^def row(\d+) : Row := ⟨(.*)⟩$", code, re.M)
        checks = re.findall(r"^theorem row(\d+)_ok : row(\d+)\.ok = true := by", code, re.M)
        seq = re.findall(r"⟨row(\d+), row(\d+)_ok⟩", code)
        assert f"def part{p.stem[1:]} : List Checked := [" in code
        assert seq == checks == [(i, i) for i, _ in fields]
        for i, literal in fields:
            data = literal.replace("true", "True").replace("false", "False")
            row = ast.literal_eval("(" + data + ")")
            assert len(row) == 15 and row[0] == int(i)
            yield row


def bareiss(g):
    m = [row[:] for row in g]
    size = len(m)
    previous = 1
    for k in range(size - 1):
        pivot = m[k][k]
        assert pivot > 0
        for i in range(k+1, size):
            for j in range(k+1, i+1):
                m[i][j], rem = divmod(pivot*m[i][j] - m[i][k]*m[j][k], previous)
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


def check_row(row, i, k, g, stats):
    index, root, second, rest, labels, blocks, shift, t, cw, inverse, kind, dual, r, w, split = row
    assert (index, root) == (i, k)
    assert shift == (32 if i == 1062988 else 28)
    sizes = [1, second, *rest]
    m = len(sizes)
    assert sum(sizes) == 29 and min(sizes) > 0
    q = unpack(5, labels, 29, False)
    assert max(q) < m and [q.count(j) for j in range(m)] == sizes
    b = matrix(5, blocks, m)
    for u in range(29):
        for v in range(29):
            assert shift*(u == v) + b[q[u]][q[v]] == g[u][v], (index, u, v)
    c = matrix(cw, inverse, m)
    assert 0 < t and w >= 15 and w >= r+10
    for a in range(m):
        for e in range(m):
            assert c[a][e] == c[e][a]
            assert shift*c[a][e] + sum(b[a][j]*sizes[j]*c[j][e] for j in range(m)) == t*b[a][e]
    positions = math.prod(u+1 for u in sizes[1:])
    tiles = second+1 if split else 1
    assert (i, root, m, shift, kind, positions, r, w, tiles) == (*stats[:5], *stats[6:])
    if kind == 0:
        assert dual == 0 and stats[5] == 0
    else:
        assert kind == 1
        d = matrix(6, dual, m)
        target = sum(d[a][e]*(shift*sizes[a]*(a == e) + sizes[a]*sizes[e]*b[a][e])
                     for a in range(m) for e in range(m))
        assert target % 31 != 0
    return positions, kind


def controls(row, i, k, gram, stats):
    for field in [0, 1, 4, 5, 6, 9]:
        damaged = list(row)
        damaged[field] ^= 1
        try:
            check_row(damaged, i, k, gram, stats)
        except AssertionError:
            continue
        raise RuntimeError(f"mutation of field {field} accepted")
    print("Rejected all 6 damaged descriptors (index, root, labels, B, shift, C).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=PROJECT / "order29.txt.gz")
    parser.add_argument("--extract", type=Path, help="optional raw input for generate.cpp")
    args = parser.parse_args()
    digest = hashlib.sha256(args.archive.read_bytes()).hexdigest()
    assert digest == REFERENCE
    print("order29.txt.gz SHA256", digest)
    with (HERE / "selection.csv").open() as f:
        selection = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    ids = [i for i, _ in selection]
    assert ids == sorted(set(ids)) and len(ids) == 1988
    with (HERE / "generation.csv").open() as f:
        stats = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    certs = list(lean_rows())
    assert ids == [r[0] for r in certs] == [r[0] for r in stats]
    chosen = set(ids)
    tally = Counter()
    total, n = 0, 0
    extracted = []
    raw_digest = hashlib.sha256()
    with gzip.open(args.archive, "rb") as stream:
        for i, line in enumerate(stream):
            raw_digest.update(line)
            if i not in chosen:
                continue
            d, *values = map(int, line.split())
            k = math.isqrt(d)
            assert k*k == d and k > RECORD and len(values) == 406
            g = [[29*(x == y) for y in range(29)] for x in range(29)]
            for x in range(29):
                for y in range(x):
                    g[x][y] = g[y][x] = values[x*(x-1)//2 + y]
            assert bareiss(g) == d*4**28
            if n == 0:
                controls(certs[n], i, k, g, stats[n])
            positions, kind = check_row(certs[n], i, k, g, stats[n])
            tally[kind] += 1
            total += positions
            n += 1
            if args.extract:
                extracted.append(str(i).encode() + b" " + line.rstrip() + b"\n")
    assert i+1 == 1062989 and n == 1988
    assert tally == Counter({0: 5, 1: 1983}) and total == 99695870
    print("uncompressed SHA256", raw_digest.hexdigest())
    print("1988/1988 selected triangles and scaled determinants verified, no reordering.")
    print("Methods", dict(sorted(tally.items())), "grid positions", total)
    print("External byte comparison passed. This does not establish selection completeness.")
    if args.extract:
        args.extract.write_bytes(b"".join(extracted))


if __name__ == "__main__":
    main()
