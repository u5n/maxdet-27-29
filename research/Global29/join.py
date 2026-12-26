"""Produce the two joins for the rank and price reductions.

Run after both independent certificate generators. Uses only Python 3.
"""
from pathlib import Path
import re

base = Path(__file__).resolve().parent

def join(rank):
    name, base_import, glob, dst, word, c, leaf, stride = (
        ("Reduce26", "RankWalk", "Ranks/Q*.lean", "fit26", "Retain", "marksOk", "rank_slice", 8)
        if rank else
        ("Price26", "Bridge", "Pages/P26_*.lean", "left26", "Reduce", "ok26_", "reduce_slice", 4))
    head = [f"import Global29.{base_import}"]
    leaves = []
    for file in sorted(base.glob(glob)):
        head.append("import Global29." + ".".join(file.relative_to(base).with_suffix("").parts))
        leaves += list(map(int, re.findall(rf"^theorem {c}(\d+) :", file.read_text(), re.M)))
    assert leaves == list(range(0,26112,stride))
    head += ["", "namespace Global29", "open Exact Matrix Upper29 Upper29.Cover",
             "set_option maxHeartbeats 50000000", "set_option maxRecDepth 20000", ""]
    def merge(xs, sep=""):
        if len(xs) == 1: return xs[0]
        i = len(xs) // 2
        return f"({word}.merge {merge(xs[:i], sep)}{sep} {merge(xs[i:], sep)})"
    blocks=[]
    for i in range(0,26112,1024):
        a=min(1024,26112-i)
        cells=[f"({leaf} {c}{j})" for j in range(i,i+a,stride)]
        block = f"{word.lower()}_{i}"
        blocks.append(block)
        expr = merge([merge(cells[k:k+8]) for k in range(0,len(cells),8)], "\n    ")
        head += [f"private theorem {block} : {word} bank26 {dst} 26 {i} {a} :=",f"  {expr}",""]
    th = "keep26" if rank else "price26"
    head += [f"theorem {th} : {word} bank26 {dst} 26 0 bank26.size :=", "  "+merge(blocks, "\n    "),""]
    if rank:
        head += ["""theorem reduce26 {X : Sq 29} {R : FSet} {d : ℕ} (_s : Signs X)
    (c : Candidate (gram X) d) (fit : Fits X)
    (place : In bank26 26 (gram X) R) : In fit26 26 (gram X) R :=
  keep26.full c fit place"""]
        th2="reduce26"
    else:
        head += ["""theorem cheaper26 {X : Sq 29} {R : FSet} {d : ℕ} (s : Signs X)
    (c : Candidate (gram X) d) (sm : Catalogue29.Smaller (gram X) (gram Xᵀ))
    (lim : Limit (gram X) R) (high : goal < (gram X).det)
    (place : In bank26 26 (gram X) R) : In left26 26 (gram X) R :=
  price26.full s c sm lim high place"""]
        th2="cheaper26"
    head += [f"\n#check {th2}",f"#print axioms {th2}","end Global29",""]
    (base/(name+".lean")).write_text("\n".join(head))

if __name__ == "__main__":
    join(True)
    join(False)
