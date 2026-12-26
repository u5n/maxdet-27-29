import Archive27.Star

/-!
# Three distinguished rows determine a signed vector on the large blocks

The distinguished rows and the star centre have pairwise inner product
−1. Their sum has squared norm 96. The six trailing coordinates already
account for this entire norm. On each large block the two off-diagonal
rows must consequently be opposite. We use the one with sum +1.
-/

namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq Signs gram)

variable {Y : Sq 27} {o : Bool} {r : I} {a : J → I}

theorem dot_row (m : Model Y o) (i j : I) :
    dot (Y i) (Y j) = if i = j then 27 else if i.val / 7 = j.val / 7 then 3 else -1 := by
  rw [dot,← Exact.gram_entry,m.rows];rfl

theorem dot_add_l (u v w : V) : dot (u+v) w = dot u w + dot v w := by
  simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_add_r (u v w : V) : dot u (v+w) = dot u v + dot u w := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem Leaders.sum (m : Model Y o) (h : Leaders Y a) (g b : J) :
    part (Y (a g)) b = T o g b := by
  rw [part_row m,action_big _ _ _ _ (h.place g),h.zero,zero_add]

theorem Leaders.own (m : Model Y o) (h : Leaders Y a) (g : J)
    (j : I) (hj : j.val / 7 = g.val) : Y (a g) j = 1 :=
  part_max m.signs _ g ((h.sum m _ _).trans (T_diag _ _)) hj

theorem Leaders.corner (s : Star Y o r) (h : Leaders Y a) (g : J)
    (j : I) (hj : 21 ≤ j.val) : Y (a g) j = Y r j :=
  s.copy (a g) (B_lt (h.place g)) (h.zero g) j hj

private theorem norm_four (s : Star Y o r) (h : Leaders Y a) :
    let v := Y (a 0) + Y (a 1) + Y (a 2) + Y r
    dot v v = 96 := by
  have u := h.place 0
  have v := h.place 1
  have w := h.place 2
  have q := s.last
  have d (i j : I) (ne : i.val / 7 ≠ j.val / 7) : dot (Y i) (Y j) = -1 := by
    rw [dot_row s.model,ite_eq_right (show i ≠ j by intro e;rw [e] at ne;exact ne rfl),
      ite_eq_right ne]
  have diag (i : I) : dot (Y i) (Y i) = 27 := by rw [dot_row s.model,ite_eq_left rfl]
  norm_num at u v w
  dsimp only
  simp only [dot_add_l,dot_add_r,diag,
    d (a 0) (a 1) (by omega),
    d (a 0) (a 2) (by omega),
    d (a 0) r (by omega),
    d (a 1) (a 0) (by omega),
    d (a 1) (a 2) (by omega),
    d (a 1) r (by omega),
    d (a 2) (a 0) (by omega),
    d (a 2) (a 1) (by omega),
    d (a 2) r (by omega),
    d r (a 0) (by omega),
    d r (a 1) (by omega),
    d r (a 2) (by omega)]
  decide

theorem Leaders.ordinary (s : Star Y o r) (h : Leaders Y a)
    (j : I) (hj : j.val < 21) :
    Y (a 0) j + Y (a 1) j + Y (a 2) j = 1 := by
  let v : V := Y (a 0) + Y (a 1) + Y (a 2) + Y r
  have norm : dot v v = 96 := norm_four s h
  have t (k : I) (hk : 21 ≤ k.val) : v k * v k = 16 := by
    simp only [v,Pi.add_apply,h.corner s _ k hk]
    rcases s.model.signs r k with z|z <;> rw [z] <;> decide
  have p (k : I) : 0 ≤ v k * v k - 16 * small k := by
    by_cases a : 21 ≤ k.val
    · rw [t k a,small,ite_eq_left a];decide
    · rw [small,ite_eq_right a,mul_zero,sub_zero]
      exact mul_self_nonneg _
  have z : ∑ k, (v k * v k - 16 * small k) = 0 := by
    rw [Finset.sum_sub_distrib,← dot,norm,← Finset.mul_sum,small_sum]
    decide
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p i)).mp z j (Finset.mem_univ _)
  rw [small,ite_eq_right (not_le.mpr hj),mul_zero,sub_zero,mul_eq_zero,or_self] at eq
  simp only [v,Pi.add_apply,s.negative j hj] at eq
  omega

def plus (o : Bool) (b : J) : J :=
  if T o 0 b = 1 then 0 else if T o 1 b = 1 then 1 else 2

def tau (o : Bool) (g b : J) := if g=b then 0 else T o g b

theorem plus_entry : ∀ o : Bool, ∀ b : J, T o (plus o b) b = 1 := by decide +kernel

def probe (Y : Sq 27) (o : Bool) (a : J → I) : V := fun j =>
  if hj : j.val < 21 then Y (a (plus o ⟨j.val/7,by omega⟩)) j else 0

theorem probe_on (Y : Sq 27) (o : Bool) (a : J → I) (j : I) (g : J)
    (hj : j.val / 7 = g.val) : probe Y o a j = Y (a (plus o g)) j := by
  rw [probe,dite_eq_left (B_lt hj)]
  have e : (⟨j.val/7,show j.val/7 < 3 by omega⟩ : J) = g := Fin.ext hj
  rw [e]

theorem probe_off (Y : Sq 27) (o : Bool) (a : J → I) (j : I) (hj : 21 ≤ j.val) :
    probe Y o a j = 0 := by
  rw [probe,dite_eq_right (not_lt.mpr hj)]

theorem probe_sq (m : Model Y o) (a : J → I) (j : I) :
    probe Y o a j * probe Y o a j = big j := by
  by_cases t : j.val < 21
  · obtain ⟨g,e⟩ := exists_B t
    rw [probe_on _ _ _ _ g e,big,small,ite_eq_right (not_le.mpr t),sub_zero]
    exact Exact.pm_sq (m.signs _ _)
  · rw [probe_off _ _ _ _ (not_lt.mp t),big,small,ite_eq_left (not_lt.mp t)]
    decide

theorem probe_part (m : Model Y o) (h : Leaders Y a) (g : J) :
    part (probe Y o a) g = 1 := by
  rw [← plus_entry o g,← h.sum m]
  apply Finset.sum_congr rfl
  intro j _
  by_cases t : j.val / 7 = g.val
  · rw [probe_on _ _ _ _ g t]
  · simp [B,t]

theorem probe_tail (Y : Sq 27) (o : Bool) (a : J → I) :
    tailSum (probe Y o a) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : 21 ≤ j.val
  · rw [probe_off _ _ _ _ e,mul_zero]
  · simp [small,e]

end Archive27.Contrast.Blocks
