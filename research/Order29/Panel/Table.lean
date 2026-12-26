import Order29.Panel.Anchor

/-!
# The short scalar tables

These checks use only the fourteen possible oriented sums on 27 signs.
They include no Gram list or assumed search output.  We keep them separate
from the deductions that give the table hypotheses.
-/
namespace Exact.DoublePanel
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I} {a b t c u v : ℤ}

def top : List ℤ := [-25,-21,-17,-13,-9,-5,-1,3,7,11,15,19,23]
def alphabet : List ℤ := 27 :: top

theorem Digit.mem (h : Digit b) : b ∈ alphabet := by
  unfold Digit at h
  simp only [alphabet,top,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem Digit.short_mem (h : Digit b) (ne : b ≠ 27) : b ∈ top :=
  (List.mem_cons.mp h.mem).resolve_left ne

theorem Short.mem (h : Short a) : a ∈ ([-1,3,-5,7] : List ℤ) := by
  simpa [Short] using h

def Exceptional (a b t : ℤ) :=
  (a = 3 ∧ b = 15 ∧ t = 3) ∨
  (a = -5 ∧ ((b = -13 ∧ t = 3) ∨ (b = 19 ∧ t = -5)))

instance : Decidable (Exceptional a b t) := by unfold Exceptional; infer_instance

set_option maxHeartbeats 3000000 in
theorem exceptional_table :
    ∀ a ∈ ([-1,3,-5,7] : List ℤ), ∀ b ∈ top, ∀ t ∈ alphabet,
      a^2 ≤ b^2 → t^2 ≤ a^2 → t ≠ -1 → Perfect (minor a b t) → Exceptional a b t := by
  decide +kernel

theorem Data.exception (h : Data X T) (nf : ∀ i, col X T i ≠ 27)
    (best : Least X T j) (short : Short (col X T j)) (ne : k ≠ j)
    (nt : inner X T j k ≠ -1) :
    Exceptional (col X T j) (col X T k) (inner X T j k) :=
  exceptional_table _ short.mem _ ((h.col_digit k).short_mem (nf k))
    _ (h.inner_digit j k).mem (best k) (h.ceiling ne) nt (h.square short ne)

/-- Compatibility of the three panel columns with sums a,b,c and
pairwise dot products t,u,v in that order. -/
def Compatible (a b t c u v : ℤ) :=
  ((55+a^2)*(b*c-55*v) - (a*b-55*t)*(a*c-55*u))^2 =
    (55*minor a b t)*(55*minor a c u)

instance : Decidable (Compatible a b t c u v) := by unfold Compatible; infer_instance

theorem Data.compatible (h : Data X T) (nk : k ≠ j) (nl : l ≠ j) (ne : k ≠ l) :
    Compatible (col X T j) (col X T k) (inner X T j k)
      (col X T l) (inner X T j l) (inner X T k l) := by
  have e := h.rank j k l
  rw [h.pair nk,h.pair nl,h.diagonal,off ne,off (Ne.symm nk),off (Ne.symm nl)] at e
  exact e.symm

set_option maxHeartbeats 500000 in
theorem negative_table :
    ∀ c ∈ ([7,-9] : List ℤ), ∀ v ∈ alphabet,
      ¬ Compatible (-5) (-13) 3 c (-1) v ∧ ¬ Compatible (-5) 19 (-5) c (-1) v := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem unit_table :
    ∀ b ∈ top, ∀ c ∈ top, ∀ v ∈ alphabet,
      Compatible (-1) b (-1) c (-1) v → v = -1 := by
  decide +kernel

/-- Coordinates on the second type of plane. One distinguished column
has (-3,1), and the other columns are initially allowed these eight types. -/
def Shape (q r : ℤ) :=
  (q = 2 ∧ -2 ≤ r ∧ r ≤ 3) ∨ (q = -1 ∧ r = -2) ∨ (q = 5 ∧ r = 2)

instance : Decidable (Shape a b) := by unfold Shape; infer_instance

def alpha (c v : ℤ) := (3*c+25-6*v)/8
def beta (c v : ℤ) := (3*c+15-8*v)/8

set_option maxHeartbeats 1000000 in
theorem coordinate_table :
    ∀ c ∈ top, ∀ v ∈ alphabet, Compatible 3 15 3 c (-1) v →
      Shape (alpha c v) (beta c v) ∧
      3*c+55 = 32*alpha c v - 24*beta c v ∧
      15*c - 55*v = 100*beta c v - 60*alpha c v := by
  decide +kernel

end Exact.DoublePanel
