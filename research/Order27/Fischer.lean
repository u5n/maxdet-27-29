import Order27.Stability

/-! # A quantitative Fischer inequality for a pair of pairs

After conditioning the second pair on the first, its determinant
loses at least the same fraction as the variance of any one member.
-/
namespace Order27.Forced
open Matrix
variable {A C T E : Mat (Fin 2)}

theorem shrink (t : T.PosDef) (c : C.PosDef) (h : (C-T).PosSemidef) :
    T.det * C 0 0 ≤ T 0 0 * C.det := by
  let v := ![-C 0 1,C 0 0]
  have e := h.dotProduct_mulVec_nonneg v
  simp only [star_trivial,dotProduct,mulVec,Fin.sum_univ_two,v,cons_val_zero,
    cons_val_one,Matrix.sub_apply,mirror c 1 0,mirror t 1 0] at e
  apply le_of_mul_le_mul_right _ (c.diag_pos (i:=0))
  rw [det_fin_two,det_fin_two,mirror c 1 0,mirror t 1 0]
  linarith only [mul_nonneg (t.diag_pos (i:=0)).le e,
    sq_nonneg (T 0 0*C 0 1 - T 0 1*C 0 0)]

theorem fischer_entry (a : A.PosDef) (c : C.PosDef)
    (p : (fromBlocks A E Eᵀ C).PosDef) {r s : ℚ} (hs : 0 < s)
    (loss : r * A 0 0 * C 0 0 ≤ s * (E 0 0)^2) :
    s * (fromBlocks A E Eᵀ C).det ≤ (s-r)*A.det*C.det := by
  let K := Eᵀ * A⁻¹ * E
  let T := C - K
  have t : T.PosDef := (schur_pd a E C).mp p
  have h : (C-T).PosSemidef := by
    rw [show C-T = K by unfold T; abel]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      a.inv.posSemidef.conjTranspose_mul_mul_same E
  have cs : (E 0 0)^2 ≤ A 0 0 * K 0 0 := by
    unfold K
    rw [Matrix.mul_assoc]
    exact coord_cs a (E.col 0) 0
  have b : r * C 0 0 ≤ s * K 0 0 := by
    apply le_of_mul_le_mul_left _ (a.diag_pos (i:=0))
    linarith only [loss,mul_le_mul_of_nonneg_left cs hs.le]
  have u : s * T.det ≤ (s-r) * C.det := by
    have f := mul_le_mul_of_nonneg_left (shrink t c h) hs.le
    have e : T 0 0 = C 0 0 - K 0 0 := rfl
    rw [e] at f
    apply le_of_mul_le_mul_right _ (c.diag_pos (i:=0))
    linarith only [f,mul_le_mul_of_nonneg_right b c.det_pos.le]
  rw [schur_det a]
  change s * (A.det*T.det) ≤ _
  linarith only [mul_le_mul_of_nonneg_left u a.det_pos.le]

theorem fischer (a : A.PosDef) (c : C.PosDef)
    (p : (fromBlocks A E Eᵀ C).PosDef) :
    (fromBlocks A E Eᵀ C).det ≤ A.det*C.det := by
  simpa only [one_mul,sub_zero] using
    fischer_entry a c p (show (0:ℚ)<1 by norm_num) (r:=0) (by simpa using sq_nonneg (E 0 0))

theorem fischer_loss (a : A.PosDef) (c : C.PosDef)
    (p : (fromBlocks A E Eᵀ C).PosDef) (u : A 0 0 ≤ 129/5) (v : C 0 0 ≤ 129/5)
    (gap : 39/50 ≤ |E 0 0|) :
    184900 * (fromBlocks A E Eᵀ C).det ≤ (184900-169)*A.det*C.det := by
  have l := mul_le_mul u v (c.diag_pos (i:=0)).le (by norm_num)
  have e := pow_le_pow_left₀ (show (0:ℚ) ≤ 39/50 by norm_num) gap 2
  rw [sq_abs] at e
  exact fischer_entry a c p (by norm_num) (by linarith only [l,e])

end Order27.Forced
