#!/usr/bin/env python3
"""Divide a fixed proof tree into manageable Lean declarations.

The Python arithmetic is used only to estimate individual job sizes.
Every branch, including the two children of each split, is certified by
the Lean kernel. All integer searches are run again in the final proofs.
"""
from __future__ import annotations

from functools import lru_cache
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIMIT = 198087192576**2


def sig(n):
    assert n > 0
    odd = False
    while n % 3 == 0:
        odd = not odd
        n //= 3
    return ((2 - n % 3) * 2 - 1) if odd else 0


@lru_cache(None)
def choices(r):
    return sorted(
        (16 * (t*(r+3) + m*(r+9) + 2*s*(2*r+9) - (t-m+2*s)**2), t + 32*m + 1024*s)
        for s in range(r+1) for m in range(r-s+1) for t in range(r-s-m+1)
    )


def work(L):
    p = prod((6+r)*6**(r-1) for r in L)
    w = sum((p//(6+r))*r for r in L)
    d = 4*p-w
    cap = 648*p - 6*w - (96*p*LIMIT+d-1)//d
    if cap < 0:
        return 2
    phase = sum(sig(24*(6+t)*(7+t)) for r in L for t in range(r))
    if (phase + sig(d*4*p) + sig(d)) % 4:
        return 50

    def visit(i, last, budget):
        if i == len(L):
            return 1
        r = L[i]
        step = p//(6+r)
        calls = 1
        for a, rank in choices(r):
            if step*a > budget:
                break
            if i and L[i-1] == r and rank < last:
                continue
            calls += visit(i+1, rank, budget-step*a)
        return calls

    return 50 + visit(0, 0, cap)


@lru_cache(None)
def estimate(m, r, rev):
    if not m:
        return work(rev[::-1])
    if not r:
        return 1
    return estimate(m,r-1,rev) + (estimate(m-r,r,(r,)+rev) if r <= m else 0)


def ids(f, m, r, rev):
    return f"walk {f} {m} {r} [" + ",".join(map(str,rev)) + "]"


def main():
    leaves = []
    joins = []

    def split(f, m, r, rev):
        weight = estimate(m,r,rev)
        if weight <= 14500:
            key = f"branch{len(leaves):03d}"
            leaves.append((key,weight,
                f"theorem {key} : {ids(f,m,r,rev)} = true := by decide +kernel"))
            return key
        assert m*r*f > 0
        left = split(f-1,m,r-1,rev)
        if r <= m:
            right = split(f-1,m-r,r,(r,)+rev)
            proof = f"splitWalk (by decide) (by decide) (by decide) {left} {right}"
        else:
            proof = f"skipWalk (by decide) (by decide) {left}"
        key = f"node{len(joins):03d}"
        joins.append(f"theorem {key} : {ids(f,m,r,rev)} = true :=\n  {proof}")
        return key

    final = split(53,26,26,())
    files = []
    batches = []
    for key, n, decl in sorted(leaves,key=lambda x:-x[1]):
        if not batches or batches[-1][0] + n > 43000 or len(batches[-1][1]) == 8:
            batches.append([0, []])
        batches[-1][0] += n
        batches[-1][1].append(decl)
    for i, (n, batch) in enumerate(batches):
        file = f"Walk{i:02d}"
        files.append(file)
        lines = ["import Order27.FourWalk", "", "namespace Order27.Four", "",
                 "set_option maxHeartbeats 1000000000", "set_option maxRecDepth 40000",
                 "set_option Elab.async false", "", *batch, "", "end Order27.Four", ""]
        (ROOT / f"{file}.lean").write_text("\n".join(lines))
    lines = [f"import Order27.{file}" for file in files] + [
        "", "namespace Order27.Four", "", *joins, "",
        f"theorem checked_walk : walk 53 26 26 [] = true := {final}",
        "", "end Order27.Four", ""]
    (ROOT / "CheckedWalk.lean").write_text("\n".join(lines))
    print(len(files), "modules", len(leaves), "leaf jobs", len(joins), "joins")


if __name__ == "__main__":
    main()
