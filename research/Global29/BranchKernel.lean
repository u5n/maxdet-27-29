import Cover.Sieve

/-!
# One-step rank gain on a packed word

A checked vector in the old null space certifies a gain of two
ranks whenever its product with the proposed row is nonzero.
The masks select unions of old classes. Inside each union we
keep the points whose new deviation vanishes. This gives upper
bounds on restricted ranks and a lower bound on the full rank,
simultaneously for the same ordered word.
-/
namespace Global29
open Upper29 Upper29.Cover Upper29.Cover.Ends Upper29.Cover.Sprint

structure Fence where
  mask : Nat
  least : Nat

namespace Fence

def items (a : Fence) : List Nat :=
  (List.range 27).filter (fun i => nibble a.mask (26-i) == 1)

def check (a : Fence) (g : Raw) (k : Nat) : Bool :=
  let t := ((a.items.map g.col).eraseDups).length
  every 32 (fun j => decide (nibble a.mask j ≤ if j<27 then 1 else 0)) &&
  decide (1 < a.least ∧ a.least ≤ a.items.length ∧ a.items.length < 27 ∧
    -1 ≤ Mark.grade a.least t (k+2))

def cleared (word : Nat) : Nat :=
  let v := word ^^^ 0x777777777777777777777777777
  let w := v ||| (v >>> 1)
  (w ||| (w >>> 2)) ^^^ 0x111111111111111111111111111

def count (a : Fence) (word : Nat) : Nat :=
  spreadWord (a.mask &&& cleared word) % 1208925819614629174706175

def permit (a : Fence) (word : Nat) : Bool :=
  decide (a.count word < a.least)

end Fence

structure Branch where
  point : Nat
  k : Nat
  bits : Nat
  vector : Nat
  fences : List Fence

namespace Branch

def mark (a : Branch) : Mark := ⟨a.point,0,a.k,a.bits⟩

def coeff (a : Branch) (i : Nat) : Int :=
  if i<27 then unpack a.vector i else 0

def check (a : Branch) (g : Raw) : Bool :=
  a.fences.isEmpty ||
    (decide (a.point<27) && (g.col a.point == []) && a.mark.works g 27 &&
      (total a.coeff 27 == 0) &&
      every 27 (fun j => applySparse a.coeff (g.col j) == 0) &&
      a.fences.all (fun u => u.check g a.k))

def flat (a : Branch) (word : Nat) : Bool :=
  let y := spreadWord word
  tap (expand a.vector 27) y 26 == 9223372036854775808 * (y % 1208925819614629174706175)

def allow (a : Branch) (word : Nat) : Bool :=
  a.fences.isEmpty || a.flat word || a.fences.all (fun u => u.permit word)

end Branch
end Global29
