import Order27.Coordinates

/-! # A rational rank-one downdate

The same lemma controls the global all-ones correction in a block
matrix and the mixed inverse form in the exceptional-edge argument.
-/
namespace Order27
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Mat ι}

def shift (B : Mat ι) (v : ι → ℚ) (t : ℚ) := B - t • vecMulVec v v

theorem shift_det (h : B.PosDef) (v : ι → ℚ) (t : ℚ) :
    (shift B v t).det = B.det * (1 - t * q B v v) := by
  have u : IsUnit B.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have eq : shift B v t = B + replicateCol Unit ((-t) • v) * replicateRow Unit v := by
    ext i j
    simp [shift, Matrix.mul_apply, vecMulVec_apply, sub_eq_add_neg, mul_assoc]
  rw [eq, det_add_replicateCol_mul_replicateRow u, det_unique (1 + _),
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc]
  change B.det * (1 + v ⬝ᵥ B⁻¹ *ᵥ ((-t) • v)) = _
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
  rfl

theorem shift_pd (h : B.PosDef) (v : ι → ℚ) {t : ℚ} (ht : 0 < t)
    (lt : t * q B v v < 1) : (shift B v t).PosDef := by
  have hs := (scalar_pd (t⁻¹)).mpr (inv_pos.mpr ht)
  let := hs.isUnit.invertible
  have inv : (scalar (t⁻¹))⁻¹ = scalar t := by
    apply Matrix.inv_eq_right_inv
    ext ⟨⟩ ⟨⟩
    simp [scalar, Matrix.mul_apply, ht.ne']
  have eq : replicateCol Unit v * scalar t * (replicateCol Unit v)ᵀ =
      t • vecMulVec v v := by
    ext i j
    simp [scalar, Matrix.mul_apply, vecMulVec_apply]
    ring
  have lt' : 0 < t⁻¹ - q B v v := by
    apply pos_of_mul_pos_right _ ht.le
    rw [mul_sub, mul_inv_cancel₀ ht.ne']
    exact sub_pos.mpr lt
  have fp := (face_pd h _ _).mpr lt'
  have sth := PosDef.fromBlocks₂₂ B (replicateCol Unit v) hs
  rw [conjTranspose_eq_transpose_of_trivial, inv, eq] at sth
  have p : (shift B v t).PosSemidef := sth.mp fp.posSemidef
  apply p.posDef_iff_det_ne_zero.mpr
  rw [shift_det h]
  exact (mul_pos h.det_pos (sub_pos.mpr lt)).ne'

/-- An inverse-form bound via a rank-one downdate and diagonal bounds.
Only a lower bound on each squared coordinate of v is used. -/
theorem shift_obstruction (h : B.PosDef) (v : ι → ℚ) {t c a : ℚ}
    (ht : 0 < t) (hc : c < 1) (ha : 0 ≤ a)
    (small : ∀ k, B k k - t * (v k)^2 ≤ a)
    (large : a ^ Fintype.card ι < B.det * (1 - c)) :
    c < t * q B v v := by
  by_contra! fail
  have good := shift_pd h v ht (fail.trans_lt hc)
  have cap := diag_bound good ha (fun k => by
    simpa only [shift, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      sq] using small k)
  rw [shift_det h] at cap
  exact large.not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_left fail 1)
    h.det_pos.le).trans cap)

end Order27
