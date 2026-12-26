#!/usr/bin/env python3
"""Check the ancillary data and independently regenerate the Lean leaves.

Run with Python 3.10 or later. --generate additionally needs g++ with
C++20, OpenMP and GMP. The Lean theorems have no Python or C++ premises.
"""
from __future__ import annotations
import argparse
from collections import Counter
import csv
from functools import lru_cache
import gzip
from hashlib import sha256
from math import isqrt
from fractions import Fraction
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parent / "Archive27"
PROJECT = HERE.parents[1]
sys.path.insert(0, str(ARCHIVE))
from verify_inputs import bareiss, REFERENCE

if not __debug__:
    raise RuntimeError("Use Python with assertion checking enabled")
TARGET = 198087192576
GENERATORS = ["tables", "walk", "duo", "tri", "pair"]


def read(line: str):
    square, *vals = map(int, line.split())
    k = isqrt(square)
    assert k*k == square and k >= TARGET and len(vals) == 351
    g = [[27]*27 for _ in range(27)]
    it = iter(vals)
    for i in range(27):
        for j in range(i):
            g[i][j] = g[j][i] = next(it)
    return k, g


def depth(g):
    # Deleting a set produces a disjoint union of cliques exactly when
    # the set meets every exceptional pair and every induced path on three
    # vertices of the graph of 3-entries. This diagnostic is outside Lean.
    n = len(g)
    bad = [(1<<i)|(1<<j) for i in range(n) for j in range(i) if g[i][j] not in (-1, 3)]
    bad += [(1<<i)|(1<<j)|(1<<k) for i in range(n) for j in range(i) for k in range(j)
            if (g[i][j] == 3)+(g[i][k] == 3)+(g[j][k] == 3) == 2]
    degree = [sum(bool(t>>i & 1) for t in bad) for i in range(n)]
    bad.sort(key=lambda t: -sum(degree[i] for i in range(n) if t>>i & 1))

    @lru_cache(None)
    def visit(active):
        for edge in bad:
            if edge & active == edge:
                best = n
                while edge:
                    bit = edge & -edge
                    best = min(best, 1 + visit(active ^ bit))
                    edge -= bit
                return best
        return 0

    result = visit((1<<n)-1)
    visit.cache_clear()
    return result


def labels(histogram: bool):
    raw = PROJECT / "order27.txt.gz"
    assert sha256(raw.read_bytes()).hexdigest() == REFERENCE
    with gzip.open(raw, "rt") as f:
        archive = [read(line) for line in f]
    extras = [read(line) for line in (ARCHIVE/"extensions.txt").read_text().splitlines()]
    target = [[27 if i == j else 3 if (i+1)//7 == (j+1)//7 else -1
               for j in range(27)] for i in range(27)]
    matrices = {"tamura": [(TARGET, target)], "archive": archive, "extra": extras}
    assert len(archive) == 3868 and len(extras) == 22
    counts = Counter()
    indices = {key: set() for key in matrices}
    with (HERE/"deletion.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            src, idx, k = row["source"], int(row["index"]), int(row["k"])
            assert 0 <= idx < len(matrices[src])
            u, g = matrices[src][idx]
            assert k == u and bareiss(g) == 4**26 * k*k
            perm = list(map(int, row["permutation"].split()))
            assert sorted(perm) == list(range(27))
            groups, last = [], []
            for group, c in enumerate(row["cells_r_t_m_s"].split()):
                r, t, m, s = map(int, c.split(","))
                assert r >= 1 and min(t, m, s, r-t-m-s) >= 0
                groups.extend([group]*r)
                last.extend([3]*t + [-5]*m + [7]*s + [-1]*(r-t-m-s))
            assert len(groups) == len(last) == 26
            for i in range(27):
                for j in range(i):
                    value = last[j] if i == 26 else 3 if groups[i] == groups[j] else -1
                    assert g[perm[i]][perm[j]] == value
            counts[src] += 1
            indices[src].add(idx)
    assert counts == {"archive": 41, "extra": 25, "tamura": 2}
    distinct = {s: len(t) for s,t in indices.items()}
    assert distinct == {"archive": 40, "extra": 22, "tamura": 1}
    print("68 labels matched, including all entries and Bareiss determinants", flush=True)
    print("label counts", dict(counts), "distinct destination indices", distinct, flush=True)
    if histogram:
        hist = Counter()
        maximum = {}
        matched = set()
        sums = []
        for i, (k, g) in enumerate(archive):
            d = depth(g)
            base = 4**26 * k**2
            assert bareiss(g) == base
            total = bareiss([[a + 1 for a in row] for row in g])
            q = Fraction(total - base, base)
            assert Fraction(27, 25) < q < 3
            sums.append(q)
            hist[d] += 1
            maximum[d] = max(k, maximum.get(d, 0))
            if d == 1:
                matched.add(i)
        assert matched == indices["archive"]
        assert dict(hist) == dict(enumerate([1, 40, 401, 1248, 1369, 636, 125, 44, 4]))
        print("archive deletion diagnostic outside Lean")
        print("deletions rows maximum_normalized_root")
        for d in sorted(hist):
            print(d, hist[d], maximum[d])
        assert min(sums) == Fraction(55, 49)
        assert max(sums) == Fraction(19, 7)
        print("archive inverse-sum diagnostic outside Lean")
        print("minimum", min(sums), "first index", sums.index(min(sums)))
        print("maximum", max(sums), "first index", sums.index(max(sums)))


def regenerate():
    # Work on copies. No source file is overwritten, even on failure.
    env = dict(os.environ, OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        out = root/"research"/"Order27"
        arc = root/"research"/"Archive27"
        out.mkdir(parents=True)
        arc.mkdir()
        for src in (HERE/"deletion.tsv", *HERE.glob("generate_*.py")):
            shutil.copyfile(src, out/src.name)
        for name in ["verify_inputs.py", "prepare.py", "generate.cpp"]:
            shutil.copyfile(ARCHIVE/name, arc/name)
        for name in ["columns.cpp", "minor.hpp"]:
            shutil.copyfile(PROJECT/name, root/name)
        for key in GENERATORS:
            script = "generate_"+key+".py"
            print("running", script, flush=True)
            subprocess.run([sys.executable, "-B", script], cwd=out, env=env, check=True)
        generated = sorted(out.glob("*.lean"))
        for src in generated:
            target = HERE/src.name
            if src.name in {"TriChecked.lean", "TriColors.lean"}:
                target = HERE/(src.name+".inc")
                endpoint = HERE/"Residual.lean"
                if not endpoint.exists():
                    endpoint = HERE.parent/"experiments"/"Order27"/"Residual.lean.in"
                root_text = endpoint.read_text()
                rows = src.read_text().splitlines()
                assert all(row in root_text.splitlines() for row in rows if row.startswith("import "))
                body = "\n".join(row for row in rows if not row.startswith("import ")).strip()
                block = f"-- BEGIN {target.name}\n{body}\n-- END {target.name}"
                assert root_text.count(block) == 1
            if src.read_bytes() != target.read_bytes():
                raise ValueError("regenerated Lean source differs: " + src.name)
        print(len(generated), "generated Lean files byte-identical", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--histogram", action="store_true")
    parser.add_argument("--generate", action="store_true")
    options = parser.parse_args()
    labels(options.histogram)
    if options.generate:
        regenerate()
