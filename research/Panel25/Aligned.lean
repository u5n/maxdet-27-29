import Panel25.Tail
import Panel25.Endpoints

/-!
# Extra linear cuts from one exceptional coordinate
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j l : I} {p q r x : Row}

def selected (X : Sq 29) (T : SetN 29) (p : Row) (l : I) : SetN 29 :=
  T.filter (fun i => p l * X i l = 1)

def count (X : Sq 29) (T : SetN 29) (p : Row) (l : I) : ℤ := (selected X T p l).card

structure Aligned (X : Sq 29) (T : SetN 29) (j : I) (p q r : Row) (l : I) : Prop where
  full : Full X T j
  finish : Finish X T j p q r
  fresh : l ≠ j
  ql : q l = p l
  rl : r l = p l

namespace Aligned
variable (g : Aligned X T j p q r l)
include g

theorem factor (i : I) : PM (p l * X i l) := by
  rcases g.finish.sp l g.fresh with a|a <;>
    rcases g.full.signs i l with b|b <;> rw [a,b,PM] <;> decide

theorem weighted (v : Row) :
    p l * (∑ i ∈ T, X i l * v i) =
      2 * (∑ i ∈ selected X T p l, v i) - ∑ i ∈ T, v i := by
  rw [selected,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  rcases g.factor i with u|u <;> simp [u]; ring

theorem diff (s : Signed x) :
    coeff p x + coeff q x + coeff r x - 14 * (p l * x l) =
    (∑ i ∈ T, z X j x i) - 2 * ∑ i ∈ selected X T p l, z X j x i := by
  have k := congrArg (p l * ·) (g.finish.recover g.full s g.fresh)
  rw [g.ql,g.rl,mul_add,g.weighted] at k
  linear_combination -k - (coeff p x + coeff q x + coeff r x) * (pm_sq (g.finish.sp l g.fresh))

theorem half (t : Tail X T x) :
    Box.Half (count X T p l) (proj X T j p q r x) := by
  refine ⟨g.finish.allowed g.full t.signed,g.finish.small g.full t,?_⟩
  have c := g.finish.costs g.full t.signed
  have d := g.full.height_le t.signed
  have v := c.localCut (Finset.filter_subset (fun i => p l * X i l = 1) T)
    (show ((selected X T p l).card : ℤ) = count X T p l from rfl) d (g.diff t.signed)
  simp only [proj,Box.cap]
  apply le_max_of_le_right
  refine le_min (c.global d) ?_
  have sig : PM (p l * x l) := by
    rcases g.finish.sp l g.fresh with a|a <;> rcases t.signed l with b|b <;>
      rw [a,b,PM] <;> decide
  rcases sig with a|a
  · rw [a,mul_one] at v
    exact le_max_of_le_left v
  · rw [a,mul_neg_one,sub_neg_eq_add] at v
    exact le_max_of_le_right v

theorem valid (t : Tail X T x) :
    Box.Admissible (count X T p l) (proj X T j p q r x) :=
  ⟨g.half t,by rw [← g.finish.neg_proj g.full t.signed]; exact g.half t.neg⟩

end Aligned
end Panel25
