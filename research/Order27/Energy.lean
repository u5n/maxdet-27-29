import Order27.Canonical

/-! # Inverse bilinear forms for one-point extensions

The two sufficient statistics are the energy of the new column in the
block diagonal inverse and its mixed product with the constant vector.
The last lemma clears the rank-one denominator before division is needed.
-/
namespace Order27
open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {D : Mat ι} {E : Mat κ}

theorem solve_pd (hd : D.PosDef) (x : ι → ℚ) : D *ᵥ D⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne'), one_mulVec]

theorem solution_unique (hd : D.PosDef) {w x : ι → ℚ} (sol : D *ᵥ w = x) : D⁻¹ *ᵥ x = w := by
  rw [← sol, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne'),
    one_mulVec]

omit [DecidableEq ι] in
theorem ones_action (w : ι → ℚ) : ones ι *ᵥ w = (1 ⬝ᵥ w) • (1 : ι → ℚ) := by
  ext i
  simp [mulVec, dotProduct]

theorem q_dense (x y : ι → ℚ) :
    24 * q (dense 6 ι) x y * (6 + Fintype.card ι) =
    (x ⬝ᵥ y) * (6 + Fintype.card ι) - (∑ i, x i) * (∑ i, y i) := by
  let w := (dense 6 ι)⁻¹ *ᵥ y
  have sol : dense 6 ι *ᵥ w = y := solve_pd (dense_pd (by decide) _) _
  rw [dense, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec,
    ones_action] at sol
  have dot (v : ι → ℚ) : 24 * (v ⬝ᵥ w) + 4 * ((1 ⬝ᵥ w) * ∑ i, v i) = v ⬝ᵥ y := by
    have z := congrArg (fun u => v ⬝ᵥ u) sol
    norm_num [dotProduct_add, dotProduct_smul, dotProduct_one] at z
    exact z
  have sum := dot 1
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at sum
  rw [← one_dotProduct y, ← dot x, ← sum]
  change 24 * (x ⬝ᵥ w) * _ = _
  ring

theorem q_dense_one (x : ι → ℚ) :
    4 * q (dense 6 ι) 1 x * (6 + Fintype.card ι) = ∑ i, x i := by
  have eq := q_dense 1 x
  simp only [one_dotProduct, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at eq
  linarith only [eq]

theorem q_join (hd : D.PosDef) (he : E.PosDef) (hj : (join D E).PosDef)
    (x y : ι ⊕ κ → ℚ) :
    q (join D E) x y = q D (x ∘ Sum.inl) (y ∘ Sum.inl) +
      q E (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  let w := Sum.elim (D⁻¹ *ᵥ (y ∘ Sum.inl)) (E⁻¹ *ᵥ (y ∘ Sum.inr))
  have sol : join D E *ᵥ w = y := by
    rw [join, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    change Sum.elim (D *ᵥ D⁻¹ *ᵥ (y ∘ Sum.inl)) (E *ᵥ E⁻¹ *ᵥ (y ∘ Sum.inr)) = _
    rw [solve_pd hd,solve_pd he]
    funext i
    cases i <;> rfl
  rw [q,solution_unique hj sol,dotProduct,Fintype.sum_sum_type]
  rfl

theorem q_relabel (D : Mat ι) (e : κ ≃ ι) (x y : κ → ℚ) :
    q (D.submatrix e e) x y = q D (x ∘ e.symm) (y ∘ e.symm) := by
  rw [q, q, inv_submatrix_equiv, submatrix_mulVec_equiv, dotProduct, dotProduct]
  exact Fintype.sum_equiv e _ _ (fun i => by simp only [Function.comp_apply, e.symm_apply_apply])

theorem q_remove_ones (hd : D.PosDef) (hg : (D - ones ι).PosDef) (x : ι → ℚ) :
    (1 - q D 1 1) * q (D - ones ι) x x =
      (1 - q D 1 1) * q D x x + (q D 1 x)^2 := by
  let w := (D - ones ι)⁻¹ *ᵥ x
  have sol : (D - ones ι) *ᵥ w = x := solve_pd hg x
  rw [Matrix.sub_mulVec, ones_action, sub_eq_iff_eq_add] at sol
  have inv := solution_unique hd sol
  rw [mulVec_add, mulVec_smul] at inv
  have dot (v : ι → ℚ) : q D v x + (1 ⬝ᵥ w) * q D v 1 = v ⬝ᵥ w := by
    rw [q, q, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, inv]
  have sum : (1 - q D 1 1) * (1 ⬝ᵥ w) = q D 1 x := by linarith only [dot 1]
  change _ * (x ⬝ᵥ w) = _
  rw [← dot x, q_symm hd x 1, mul_add, ← mul_assoc (1 - q D 1 1) (1 ⬝ᵥ w), sum, sq]

theorem face_remove_ones (hd : D.PosDef) (hg : (D - ones ι).PosDef) (x : ι → ℚ) (n : ℚ) :
    (face (D - ones ι) x n).det =
      D.det * ((n - q D x x) * (1 - q D 1 1) - (q D 1 x)^2) := by
  have det : (D - ones ι).det = D.det * (1 - q D 1 1) := by
    simpa [shift,ones] using shift_det hd 1 1
  rw [face_det hg,det,mul_assoc,mul_sub (1 - q D 1 1),q_remove_ones hd hg]
  ring

end Order27
