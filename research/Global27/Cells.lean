import Global27.Tangent

/-! # Conditional determinant upper bounds from equal profiles -/
namespace Global27.Width
open Matrix Order27 Hull
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    {u : α → β} {d : β → ℕ} {H : Mat α}

theorem test_q (p : H.PosDef) (x y : α → ℚ) :
    2*(x ⬝ᵥ y) - y ⬝ᵥ H *ᵥ y ≤ q H x x := by
  have h := q_nn p (x-H *ᵥ y)
  rw [q_sub p] at h
  unfold q at h ⊢
  have r : H⁻¹ *ᵥ (H *ᵥ y) = y := by
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'),one_mulVec]
  rw [r,dotProduct_comm (H *ᵥ y) y] at h
  linarith

omit [DecidableEq α] in
theorem class_sum (u : α → β) (b : β) (c : ℚ) :
    (∑ i, if u i=b then c else 0) = fibre u b * c := by
  rw [← Finset.sum_filter,Finset.sum_const,fibre,Fintype.card_subtype,nsmul_eq_mul]

def base (t : ℕ) : ℚ := 4*t/7

def atDiag (i j : α) : ℚ := if i=j then 24 else 0

structure Cells (H : Mat α) (u : α → β) (d : β → ℕ) : Prop where
  pd : H.PosDef
  same : ∀ i j, u i=u j → H i j ≤ atDiag i j + base (d (u i))
  full : ∀ i j, u i=u j → 0 < d (u i) → H i j = atDiag i j + base (d (u i))
  away : ∀ i j, u i ≠ u j → H i j ≤ 0

omit [Fintype α] [DecidableEq β] in
theorem Cells.restrict (c : Cells H u d) (i : α) :
    Cells (front H i) (u ∘ Subtype.val) d := by
  refine ⟨c.pd.submatrix Subtype.val_injective,?_,?_,fun a b e => c.away a b e⟩
  · intro a b e
    simpa only [front,Matrix.submatrix_apply,Function.comp_apply,atDiag,Subtype.val_inj] using c.same a b e
  intro a b e p
  simpa only [front,Matrix.submatrix_apply,Function.comp_apply,atDiag,Subtype.val_inj] using c.full a b e p

theorem Cells.row (c : Cells H u d) (i : α) (v : α → ℚ) (nn : ∀ j, 0 ≤ v j)
    (flat : ∀ j, u j=u i → v j=v i) :
    (H *ᵥ v) i ≤ (24+fibre u (u i)*base (d (u i)))*v i := by
  calc
    _ ≤ ∑ j, ((if j=i then 24*v i else 0) +
        (if u j=u i then base (d (u i))*v i else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases e : u j=u i
      · rw [flat j e,ite_eq_left e]
        have s := mul_le_mul_of_nonneg_right (c.same i j e.symm) (nn i)
        by_cases eq : j=i
        · simpa [atDiag,eq,add_mul] using s
        simpa [atDiag,eq,Ne.symm eq] using s
      have ne : j ≠ i := fun m => e (congrArg u m)
      rw [ite_eq_right e,ite_eq_right ne,zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg (c.away i j (Ne.symm e)) (nn j)
    _ = _ := by
      rw [Finset.sum_add_distrib,class_sum u (u i)]
      simp
      ring

theorem Cells.face_test (c : Cells H u d) (b : β) (x : α → ℚ)
    (eq : ∀ i, u i=b → x i=base (d b)) :
    (fibre u b:ℚ) * base (d b)^2/(24+fibre u b*base (d b)) ≤ q H x x := by
  let a := base (d b)
  let k : ℚ := fibre u b
  let t := a/(24+k*a)
  let v := fun i => if u i=b then t else 0
  have ha : 0 ≤ a := by unfold a base;positivity
  have hk : 0 ≤ k := by unfold k;positivity
  have den : 0 < 24+k*a := by positivity
  have nn (i) : 0 ≤ v i := by unfold v t;split <;> positivity
  have dot : x ⬝ᵥ v = k*(a*t) := by
    rw [dotProduct]
    change _ = (fibre u b:ℚ)*(a*t)
    rw [← class_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : u i=b
    · simp [v,h,eq _ h,a]
    simp [v,h]
  have le : v ⬝ᵥ H *ᵥ v ≤ x ⬝ᵥ v := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : u i=b
    · have bound := c.row i v nn (fun j e => by simp [v,h,e])
      rw [h,show v i=t from ite_eq_left h] at bound
      have ht : (24+k*a)*t=a := by unfold t;field_simp
      rw [eq i h,mul_comm (base (d b)) (v i)]
      exact mul_le_mul_of_nonneg_left (bound.trans_eq ht) (nn i)
    simp [v,h]
  have bound := test_q c.pd x v
  have eq' : k*a^2/(24+k*a)=k*(a*t) := by unfold t;ring
  exact eq'.trans_le (dot.symm.trans_le (by linarith))

end Global27.Width
