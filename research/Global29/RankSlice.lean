import Global29.Check
import Global29.RankCheck

/-!
# Streaming reduction by the rank test

Every removed entry is matched against its full balanced key before
running the rank test. Each retained entry copies its key exactly.
-/
namespace Global29
open Upper29 Upper29.Cover

structure RankCert where
  blanks : Nat
  cols : Nat
  mark : Mark

def RankCert.raw (q : RankCert) (r : Nat) := sparseRaw q.blanks (r-q.blanks) q.cols

def RankCert.check (q : RankCert) (r : Nat) (z : Int) : Bool :=
  let g := q.raw r
  suitable g r && (key r g == z) && q.mark.check g r

def rankSlice (src dst : Layer) (r : Nat) : Nat → Nat → Nat → List (Option RankCert) → Bool
  | _, _, 0, [] => true
  | i, j, n+1, (some q)::rest =>
    q.check r (src.get i) && rankSlice src dst r (i+1) j n rest
  | i, j, n+1, none::rest =>
    decide (j < dst.size) && (src.get i == dst.get j) && rankSlice src dst r (i+1) (j+1) n rest
  | _, _, _, _ => false

end Global29
