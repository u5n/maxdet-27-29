import Archive27.Refinement

/-!
# Row sums and the exceptional multiplicities

In normal form the 21 ordinary rows have sums in {7,-1,-9,-17}.
The six trailing rows have sums in {3,-5,-13}. The multiplicity of
-13 is half the number of edges at a multiple row of the small corner.
The multiplicity of -17 is the row mark.
-/
namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq)

variable {Y : Sq 27} {o : Bool}

def tally (Y : Sq 27) (a : ℤ) : ℤ := ∑ i, if line Y i = a then 1 else 0

def rowMark (Y : Sq 27) : ℤ := if mark Y then 1 else 0

def finalLines (v : ℤ) : ℤ := if v = 3 ∨ v = -5 ∨ v = -13 then 1 else 0

theorem first_options (m : Model Y o) (i : I) (hi : i.val < 21) :
    line Y i = 7 ∨ line Y i = -1 ∨ line Y i = -9 ∨ line Y i = -17 := by
  have lo : -6 ≤ x Y i := by
    have u : 0 ≤ ∑ j, (small j * Y i j + small j) := by
      apply Finset.sum_nonneg
      intro j _
      rcases m.signs i j with e|e <;> unfold small <;> split <;> rw [e] <;> decide
    rw [Finset.sum_add_distrib,← tailSum,← x,small_sum] at u
    omega
  have a := c_upper m i hi
  rw [c_big _ _ hi] at a
  have p := x_even m.signs i
  rw [first_sum m _ hi]
  omega

theorem last_options (m : Model Y o) (i : I) (hi : 21 ≤ i.val) :
    line Y i = 3 ∨ line Y i = -5 ∨ line Y i = -13 := by
  have a := x_count m.signs _ hi
  have d := no_three m.transpose i
  rw [last_sum m _ hi]
  omega

theorem identify (m : Model Y o) (i : I) :
    finalLines (line Y i) = small i := by
  by_cases b : 21 ≤ i.val
  · rw [small,ite_eq_left b,finalLines,ite_eq_left (last_options m i b)]
  have n := first_options m i (not_le.mp b)
  rw [small,ite_eq_right b,finalLines,ite_eq_right (by omega)]

theorem double_iff (m : Model Y o) (i : I) :
    line Y i = -13 ↔ colDefects Yᵀ i = 2 := by
  by_cases b : 21 ≤ i.val
  · rw [last_sum m _ b]
    have t := x_count m.signs _ b
    omega
  have n := first_options m i (not_le.mp b)
  have t : colDefects Yᵀ i = 0 := by simp [colDefects,b]
  omega

theorem heavy_count (m : Model Y o) : tally Y (-17) = rowMark Y := by
  by_cases b : mark Y = true
  · obtain ⟨i,h⟩ := (marked m).mp b
    rw [tally,Finset.sum_eq_single i,ite_eq_left h.value,rowMark,ite_eq_left b]
    · intro j _ ne
      apply ite_eq_right
      intro e
      by_cases a : j.val < 21
      · rw [first_sum m _ a] at e
        exact ne (h.unique ⟨m,a,by omega⟩)
      have q := last_options m _ (not_lt.mp a)
      omega
    simp
  rw [rowMark,ite_eq_right b]
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun e => b (by rw [mark,decide_eq_true_eq];exact ⟨i,e⟩))

theorem double_count (m : Model Y o) :
    2 * tally Y (-13) = (Corner.amount Y 2 : ℤ) := by
  by_cases h : ∃ i, line Y i = -13
  · obtain ⟨i,e⟩ := h
    have hi : 21 ≤ i.val := by
      by_contra! b
      have a := first_options m _ b
      omega
    have deg := (double_iff m i).mp e
    have n : tally Y (-13) = 1 := by
      rw [tally,Finset.sum_eq_single i,ite_eq_left e]
      · intro j _ ne
        apply ite_eq_right
        intro bad
        by_cases b : 21 ≤ j.val
        · have a := m.transpose.degrees i j hi b ne.symm
          have d := (double_iff m _).mp bad
          omega
        have a := first_options m _ (not_le.mp b)
        omega
      simp
    let v : Corner.Vertex := ⟨i,hi⟩
    have rel (a : Corner.Edge Y) : Corner.color a = 2 ↔ Corner.project true a = v := by
      rw [show (2:Fin 3) = Corner.tag true by rfl,Corner.color_tag m]
      constructor
      · intro high
        by_contra bad
        have ne : (Corner.project true a).val ≠ i := fun b => bad (Subtype.ext b)
        have u := m.transpose.degrees _ _ (Corner.project true a).property hi ne
        change 1 < colDefects Yᵀ (Corner.project true a) at high
        omega
      intro q
      rw [Corner.valency,q]
      change 1 < colDefects Yᵀ i
      omega
    have t : Corner.amount Y 2 = Corner.degree Y true v := by
      rw [← Corner.fibre_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight rel)
    change Corner.amount Y 2 = colDefects Yᵀ i at t
    rw [n,t,deg]
    decide
  have a : tally Y (-13) = 0 :=
    Finset.sum_eq_zero (fun i _ => ite_eq_right (fun e => h ⟨i,e⟩))
  have t : Corner.amount Y 2 = 0 := by
    by_contra bad
    have pos : 0 < Fintype.card {e : Corner.Edge Y // Corner.color e = Corner.tag true} :=
      Nat.pos_of_ne_zero bad
    obtain ⟨⟨e,he⟩⟩ := Fintype.card_pos_iff.mp pos
    have lo := (Corner.color_tag m true e).mp he
    change 1 < colDefects Yᵀ (Corner.project true e) at lo
    have hi := no_three m.transpose (Corner.project true e)
    exact h ⟨_,(double_iff m _).mpr (by omega : colDefects Yᵀ (Corner.project true e) = 2)⟩
  rw [a,t];decide

#print axioms heavy_count
#print axioms double_count

end Archive27.Contrast.Blocks
