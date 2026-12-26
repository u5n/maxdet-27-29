#!/usr/bin/env python3
"""Regenerate or verify the separate 22-row extension family."""
import argparse
from collections import Counter
from pathlib import Path
import math

from prepare import HERE, records, code
from verify_inputs import bareiss, check_descriptor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="output of generate.cpp --extensions")
    parser.add_argument("--write", action="store_true", help="regenerate Extra.lean")
    args = parser.parse_args()
    chosen = (HERE / "extensions.txt").read_text().splitlines()
    manifest = (HERE / "extensions.map").read_text().splitlines()
    with args.source.open() as f:
        data = list(records(f))
    assert len(chosen) == len(data) == len(manifest) == 22
    methods = Counter()
    src = """import Archive27.Matrix

/-!
# Twenty-two auxiliary one-vertex extensions

These independent records are numbered locally from zero.  Their identifiers
are not positions in the order-27 archive.  See extensions.txt and
extensions.map.  The inputs arise in the order-27 extension argument.
-/

namespace Archive27.Extra

set_option maxHeartbeats 1000000000
set_option maxRecDepth 10000
set_option Elab.async false

"""
    names = []
    for idx, (line, meta, (row, stats)) in enumerate(zip(chosen, manifest, data)):
        d, *v = map(int,line.split())
        k = math.isqrt(d)
        i, root = map(int,meta.split()[:2])
        assert (i,root) == (idx,k) and d == k*k and len(v) == 351
        g = [[27*(i==j) for j in range(27)] for i in range(27)]
        for i in range(27):
            for j in range(i):
                g[i][j] = g[j][i] = v[i*(i-1)//2+j]
        assert bareiss(g) == d*4**26
        _, method = check_descriptor(row,idx,k,g,stats,False)
        methods[method] += 1
        name = f"row{idx:02}"
        names.append(name)
        src += f"""def {name} : Row := {code(row)}
theorem {name}_ok : {name}.ok = true := by decide +kernel
theorem {name}_exclude {{X : Exact.Sq 27}} (s : Exact.Signs X) :
    Exact.gram X ≠ {name}.G := {name}.exclude {name}_ok s

"""
    src += "def checked : List Checked := [\n  " + ",\n  ".join(
        "⟨"+s+", "+s+"_ok⟩" for s in names) + """]

theorem length : checked.length = 22 := by decide +kernel

theorem excludes {c : Checked} (_ : c ∈ checked) {X : Exact.Sq 27} (s : Exact.Signs X) :
    Exact.gram X ≠ c.val.G := c.val.exclude c.property s

#print axioms excludes
end Archive27.Extra
"""
    assert methods == Counter({0:6,1:16})
    print("All 22 auxiliary matrices and determinant labels verified, 6 empty, 16 mod 31.")
    dest = HERE / "Extra.lean"
    if args.write:
        dest.write_text(src, encoding="utf8")
    else:
        assert dest.read_text("utf8") == src
        print("Extension Lean source matches the checked input data.")


if __name__ == "__main__":
    main()
