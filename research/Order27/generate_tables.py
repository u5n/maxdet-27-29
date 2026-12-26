#!/usr/bin/env python3
"""Emit closed Lean data and search jobs. No proof trusts this script."""
from __future__ import annotations

import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def records():
    with (ROOT / "deletion.tsv").open() as f:
        for i, row in enumerate(csv.DictReader(f, delimiter="\t")):
            cells = [tuple(map(int, e.split(","))) for e in row["cells_r_t_m_s"].split()]
            perm = list(map(int, row["permutation"].split()))
            assert sorted(perm) == list(range(27))
            assert sum(r for r, *_ in cells) == 26
            yield f"label{i:02d}", cells, row["source"], int(row["index"]), perm


def array(parts):
    return "[" + ",".join(map(str, parts)) + "]"


def keys():
    out = ["import Order27.FourSearch", "",
           "/-! # One-point labels used at the successful square leaves",
           "", "Generated from deletion.tsv. The branch check proves completeness and",
           "the separate matrix checks certify the meaning of each label.", "-/",
           "namespace Order27.Four", ""]
    ids = []
    for key, cells, *_ in records():
        ids.append(key)
        L = array(r for r, *_ in cells)
        D = array(f"⟨{t},{m},{s}⟩" for r, t, m, s in cells)
        out.append(f"def {key} : Record := ({L},{D})")
    out.extend(["", "def catalogue : List Record := " + array(ids), "", "end Order27.Four", ""])
    (ROOT / "FourKeys.lean").write_text("\n".join(out))



def bindings():
    specs = list(records())
    ids = [key for key,*_ in specs]
    names = []
    for base in range(0,len(specs),4):
        name = f"Bind{base//4:02d}"
        names.append(name)
        imports = {"Order27.FourKeys","Order27.Bindings"}
        inner = []
        for key,cells,source,idx,perm in specs[base:base+4]:
            x = []
            for r,t,m,s in cells:
                x.extend([3]*t+[-5]*m+[7]*s+[-1]*(r-t-m-s))
            assert len(x) == 26
            if source == "tamura":
                A = "Order27.target"
                proof = "(.inl rfl)"
            else:
                if source == "extra":
                    imports.add("Archive27.Extra")
                    row = f"Archive27.Extra.row{idx:02d}"
                else:
                    imports.add("Archive27.Matrix")
                    imports.add(f"Archive27.Data.P{idx//48:03d}")
                    row = f"Archive27.Data.row{idx:04d}"
                A = row+".G"
                proof = f"(.inr (fun s => {row}.exclude {row}_ok s))"
            inner.extend([f"theorem {key}_ok : Certified {key} := by",
                f"  refine bind_label {key} {A}",
                f"    {array(x)}",
                f"    {array(perm)}",
                f"    (by decide) {proof} ?_ ?_ ?_ ?_",
                "  · unfold Letters", "    decide +kernel", "  · decide +kernel",
                "  · decide +kernel", "  · decide +kernel", ""])
        output = ["import "+i for i in sorted(imports)] + [
            "", "namespace Order27.Four", "",
            "set_option maxHeartbeats 1000000000", "set_option maxRecDepth 40000",
            "set_option Elab.async false", "", *inner, "end Order27.Four", ""]
        (ROOT / f"{name}.lean").write_text("\n".join(output))
    out = ["import Order27."+name for name in names] + [
        "", "namespace Order27.Four", "",
        "theorem all_certified : ∀ k ∈ catalogue, Certified k := by",
        "  simp only [catalogue,List.forall_mem_cons]",
        "  exact ⟨" + ",\n    ".join(k+"_ok" for k in ids) + ", by simp⟩", "",
        "end Order27.Four", ""]
    (ROOT/"AllCertified.lean").write_text("\n".join(out))


if __name__ == "__main__":
    keys()
    bindings()
