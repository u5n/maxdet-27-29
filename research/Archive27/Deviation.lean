import Archive27.Marked

/-!
# A deviation vector attached to the last six columns

Relative to the baseline -2 on the large blocks and 4 on the small
block, the six-coordinate row sums have a short integer deviation
vector. Its two moments and its action under the transpose are rigid.
-/
namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq)

variable {Y : Sq 27} {o : Bool} {r : I}

def c (Y : Sq 27) (i : I) := x Y i + 2 - 6 * small i

theorem c_big (Y : Sq 27) (i : I) (a : i.val < 21) : c Y i = x Y i + 2 := by
  simp [c,small,not_le.mpr a]

theorem c_small (Y : Sq 27) (i : I) (a : 21 ≤ i.val) : c Y i = x Y i - 4 := by
  rw [c,small,ite_eq_left a]
  ring

theorem heavy_c (h : Heavy Y o r) : c Y r = -4 := by
  rw [c_big _ _ h.main,h.low];decide

theorem c_even (m : Model Y o) (i : I) : 2 ∣ c Y i := by
  have e := x_even m.signs i
  unfold c
  omega

theorem c_upper (m : Model Y o) (i : I) (a : i.val < 21) : c Y i ≤ 2 := by
  obtain ⟨g,hg⟩ := exists_B a
  have b := part_bound m.signs i g
  rw [part_row m,action_big _ _ _ _ hg,T_diag] at b
  rw [c_big _ _ a]
  omega

theorem c_tail_sign (h : Heavy Y o r) (i : I) (a : 21 ≤ i.val) :
    c Y i = 0 ∨ c Y i = 2 := by
  have b := h.last i a
  have d := x_count h.model.signs _ a
  rw [c_small _ _ a]
  omega

theorem x_action (m : Model Y o) (j : I) :
    ∑ i, x Y i * Y i j = -6 + 48*small j := by
  have val : ∀ k : I, ∑ l, small l * winner l k = -6 + 48*small k := by decide +kernel
  rw [← val j,← m.cols]
  simp only [x,tailSum,Finset.sum_mul,Exact.gram_entry,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [mul_assoc,Finset.mul_sum]

theorem c_action (m : Model Y o) (j : I) :
    ∑ i, c Y i * Y i j = 8*big j + 2*x Yᵀ j := by
  have e : ∑ i, c Y i * Y i j =
      (∑ i, x Y i * Y i j) + 2*line Yᵀ j - 6*x Yᵀ j := by
    simp only [line,x,tailSum,Matrix.transpose_apply,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold c x tailSum
    ring
  rw [e,x_action m]
  by_cases hj : j.val < 21
  · rw [first_sum m.transpose _ hj,big,small,ite_eq_right (not_le.mpr hj)];ring
  rw [last_sum m.transpose _ (not_lt.mp hj),big,small,ite_eq_left (not_lt.mp hj)];ring

theorem x_norm (m : Model Y o) : ∑ i, x Y i * x Y i = 252 := by
  calc
    _ = ∑ i, ∑ j, small j * (x Y i * Y i j) := by
      apply Finset.sum_congr rfl
      intro i _
      conv => lhs;rhs;rw [x,tailSum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, small j * (-6 + 48*small j) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,x_action m]
    _ = _ := by decide +kernel

theorem c_total (m : Model Y o) : total (c Y) = 3*cornerSum Y - 84 := by
  have e (i : I) : big i * c Y i = big i * x Y i + 2*big i := by
    unfold c big small
    split <;> ring
  have h := total_x m
  unfold total at h ⊢
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,h,big_sum]
  ring

theorem c_tail (Y : Sq 27) : tailSum (c Y) = cornerSum Y - 24 := by
  have e (i : I) : small i * c Y i = small i * x Y i - 4*small i := by
    unfold c small
    split <;> ring
  have h := x_tail Y
  unfold tailSum at h ⊢
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,h,small_sum]
  ring

theorem c_sum (m : Model Y o) : ∑ i, c Y i = 4*cornerSum Y - 108 := by
  rw [all,c_total m,c_tail]
  ring

theorem c_part (m : Model Y o) (g : J) : part (c Y) g = cornerSum Y - 28 := by
  have e (i : I) : B g i * c Y i = B g i * x Y i + 2*B g i := by
    by_cases d : i.val/7=g.val
    · rw [c_big _ _ (B_lt d)];ring
    simp [B,d]
  have h := part_x m g
  unfold part at h ⊢
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,h,B_sum]
  ring

theorem c_norm (m : Model Y o) : ∑ i, c Y i * c Y i = 4*cornerSum Y - 72 := by
  have e (i : I) : c Y i * c Y i =
      x Y i * x Y i + 4*(big i*x Y i) - 8*(small i*x Y i) + 4*big i + 16*small i := by
    unfold c big small
    split <;> ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,x_norm m,
    big_sum,small_sum]
  have h := total_x m
  have t := x_tail Y
  unfold total at h
  unfold tailSum at t
  linarith only [h,t]

private theorem gap (b : ℤ) (v : I → ℤ) (e : ∀ i, 2 ∣ v i) (p : v r = -4)
    (u : b = 2 ∨ b = -2) :
    16 + b * (-4) ≤ ∑ i, (v i*v i + b*v i) := by
  have step (i : I) : 0 ≤ v i * v i + b*v i := by
    have t := e i
    rcases show v i ≤ -2 ∨ v i = 0 ∨ 2 ≤ v i by omega with a|a|a <;>
      rcases u with rfl|rfl <;> nlinarith
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => v i*v i+b*v i)
    (fun i _ => step i) (Finset.mem_univ r)
  rw [p] at h
  exact h

theorem Heavy.interval (h : Heavy Y o r) : 3 ≤ defects Y ∧ defects Y ≤ 5 := by
  have a := gap 2 (c Y) (c_even h.model) (heavy_c h) (.inl rfl)
  have b := gap (-2) (c Y) (c_even h.model) (heavy_c h) (.inr rfl)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,c_sum h.model,c_norm h.model] at a b
  have d := corner_count h.model.signs
  omega

#print axioms c_action
#print axioms Heavy.interval

end Archive27.Contrast.Blocks
