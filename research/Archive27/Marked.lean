import Archive27.NoStar

/-!
# Two marks refining the corner code

A heavy row has exactly five positive entries. In the two-sided normal
form it occurs in an ordinary block, where all of its last six entries
are negative. There is at most one heavy row. Its presence precludes
a double centre in the rows of the trailing corner. The column version
is obtained by transposition.
-/
namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq Signs gram)

variable {Y : Sq 27} {o : Bool} {r i : I}

def line (Y : Sq 27) (i : I) := ∑ j, Y i j

def mark (Y : Sq 27) : Bool := decide (∃ i, line Y i = -17)

structure Heavy (Y : Sq 27) (o : Bool) (r : I) : Prop where
  model : Model Y o
  main : r.val < 21
  low : x Y r = -6

theorem first_sum (m : Model Y o) (i : I) (hi : i.val < 21) :
    line Y i = 4*x Y i + 7 := by
  rw [line,all,total_big m i hi,← x]
  ring

theorem last_sum (m : Model Y o) (i : I) (hi : 21 ≤ i.val) :
    line Y i = 4*x Y i - 21 := by
  rw [line,all,total_small m i hi,← x]
  ring

theorem Heavy.value (h : Heavy Y o r) : line Y r = -17 := by
  rw [first_sum h.model r h.main,h.low]
  decide

theorem marked (m : Model Y o) : mark Y = true ↔ ∃ r, Heavy Y o r := by
  rw [mark,decide_eq_true_eq]
  constructor
  · rintro ⟨r,h⟩
    by_cases b : r.val < 21
    · rw [first_sum m _ b] at h
      exact ⟨r,m,b,by omega⟩
    have w := not_lt.mp b
    have a := x_count m.signs _ w
    have d := no_three m.transpose r
    rw [last_sum m _ w] at h
    omega
  rintro ⟨r,h⟩
  exact ⟨r,h.value⟩

theorem Heavy.last_negative (h : Heavy Y o r) (i : I) (hi : 21 ≤ i.val) :
    Y r i = -1 := by
  have n (j : I) : 0 ≤ small j * Y r j + small j := by
    rcases h.model.signs r j with a|a <;> unfold small <;> split <;> rw [a] <;> decide
  have z : ∑ j, (small j * Y r j + small j) = 0 := by
    rw [Finset.sum_add_distrib,← tailSum,← x,h.low,small_sum]
    decide
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => n j)).mp z i (Finset.mem_univ _)
  rw [small,ite_eq_left hi,one_mul] at e
  omega

theorem Heavy.other (h : Heavy Y o r) (i : I) (ne : i ≠ r) :
    -10 - (if i.val/7 = r.val/7 then 3 else -1) ≤ line Y i := by
  have e : 0 ≤ ∑ j, (1 + Y i j + Y r j + Y i j * Y r j) := by
    apply Finset.sum_nonneg
    intro j _
    rcases h.model.signs i j with a|a <;> rcases h.model.signs r j with b|b <;>
      rw [a,b] <;> decide
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Exact.gram_entry,h.model.rows,winner,Matrix.of_apply,
    ite_eq_right ne] at e
  rw [← line,← line,h.value] at e
  omega

theorem Heavy.unique (h : Heavy Y o r) (k : Heavy Y o i) : i = r := by
  by_contra ne
  have t := h.other i ne
  rw [k.value] at t
  split at t <;> omega

theorem Heavy.last (h : Heavy Y o r) (i : I) (hi : 21 ≤ i.val) :
    colDefects Yᵀ i ≤ 1 := by
  have a := h.main
  have t := h.other i (by intro e;rw [e] at hi;omega)
  rw [last_sum h.model _ hi,ite_eq_right (show i.val/7 ≠ r.val/7 by omega)] at t
  have q := x_count h.model.signs _ hi
  omega

theorem Heavy.single (h : Heavy Y o r) : Corner.amount Y 2 = 0 := by
  by_contra bad
  have pos : 0 < Fintype.card {e : Corner.Edge Y // Corner.color e = Corner.tag true} :=
    Nat.pos_of_ne_zero bad
  obtain ⟨⟨e,he⟩⟩ := Fintype.card_pos_iff.mp pos
  exact (not_lt_of_ge (h.last _ (Corner.project true e).property))
    ((Corner.color_tag h.model true e).mp he)

/-- A same-group row of sum 7 contains all five positives of a heavy row. -/
theorem Heavy.contains (h : Heavy Y o r) (i : I) (hi : i.val/7 = r.val/7)
    (v : x Y i = 0) (j : I) (e : Y r j = 1) : Y i j = 1 := by
  have ne : i ≠ r := by intro a;rw [a,h.low] at v;omega
  have n (k : I) : 0 ≤ 1 + Y r k - Y i k - Y i k * Y r k := by
    rcases h.model.signs r k with a|a <;> rcases h.model.signs i k with b|b <;>
      rw [a,b] <;> decide
  have z : ∑ k, (1 + Y r k - Y i k - Y i k * Y r k) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,← line,h.value,
      ← line,first_sum h.model _ (by have := h.main;omega),v,
      ← Exact.gram_entry,h.model.rows,winner,Matrix.of_apply,ite_eq_right ne,ite_eq_left hi]
    decide
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n k)).mp z j
    (Finset.mem_univ _)
  rw [e,mul_one] at t
  omega

/-- A row of sum -9 in another group is disjoint from the heavy positives. -/
theorem Heavy.avoids (h : Heavy Y o r) (i : I) (hi : i.val < 21)
    (other : i.val/7 ≠ r.val/7) (v : x Y i = -4) (j : I) (e : Y r j = 1) :
    Y i j = -1 := by
  have ne : i ≠ r := by intro a;rw [a] at other;exact other rfl
  have n (k : I) : 0 ≤ 1 + Y i k + Y r k + Y i k * Y r k := by
    rcases h.model.signs i k with a|a <;> rcases h.model.signs r k with b|b <;>
      rw [a,b] <;> decide
  have z : ∑ k, (1 + Y i k + Y r k + Y i k * Y r k) = 0 := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,← line,first_sum h.model _ hi,v,
      ← line,h.value,← Exact.gram_entry,h.model.rows,winner,Matrix.of_apply,ite_eq_right ne,
      ite_eq_right other]
    decide
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n k)).mp z j
    (Finset.mem_univ _)
  rw [e,mul_one] at t
  omega

#print axioms Heavy.unique
#print axioms Heavy.single

end Archive27.Contrast.Blocks
