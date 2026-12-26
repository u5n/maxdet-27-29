import Cover.Sprint
import Global29.RankCheck

/-! Width restriction on the first repeated block.
The direction is read once, just after consuming the first f digits.
In the restricted mode subsequent equal columns must take equal digits.
-/
namespace Upper29.Cover.Ends

structure Gate where
  f : Nat
  run : Nat
  k : Nat
  bits : Nat

def Gate.mark (a : Gate) : Global29.Mark := ⟨0,0,a.k,a.bits⟩

def Gate.check (a : Gate) (g : Raw) : Bool :=
  (a.f == 0) || (decide (1 < a.run ∧ a.run ≤ a.f ∧ a.f ≤ 26 ∧
      -1 ≤ Global29.Mark.grade a.run 1 (a.k+2)) &&
    every a.f (fun j => g.col j == []) &&
    a.mark.works g 27)

def nibble (z i : Nat) := (z >>> (4*i)) &&& 15

def Gate.force (a : Gate) (z : Nat) : Bool :=
  a.f != 0 && (List.range (a.f+1-a.run)).any fun i =>
    nibble z i == nibble z (i+a.run-1)

def Gate.same (a : Gate) (z : Nat) : Bool :=
  nibble z 0 == nibble z (a.f-1)

end Upper29.Cover.Ends
