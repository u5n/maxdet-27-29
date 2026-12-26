import Six29.Basic

/-!
# Compression with no matrix inversion

A block determinant at each of two identity pivots and a diagonal
rescaling give the dimensional factor of 28²³ over the integers.
-/
namespace Six29
open Exact Matrix

theorem sylvester (A : Matrix I J ℤ) (B : Matrix J I ℤ) :
    ((28:ℤ) • (1 : Sq 29) + A * B).det =
      28^23 * ((28:ℤ) • (1 : Sq 6) + B * A).det := by
  let U := (28:ℤ) • (1 : Sq 29)
  let V := (28:ℤ) • (1 : Sq 6)
  have eq :
      fromBlocks U 0 0 (1 : Sq 6) * fromBlocks 1 (-A) B V =
      fromBlocks U (-A) B 1 * fromBlocks (1 : Sq 29) 0 0 V := by
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,Matrix.one_mul,
      zero_add,add_zero,smul_zero,U,V,Matrix.smul_mul,Matrix.mul_smul]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_one₁₁,Matrix.det_fromBlocks_one₂₂,Matrix.mul_neg,Matrix.neg_mul,
    sub_neg_eq_add,sub_neg_eq_add,det_one,det_one,mul_one,one_mul] at h
  have u : U.det = 28^29 := by unfold U; rw [det_smul,det_one,mul_one,Fintype.card_fin]
  have v : V.det = 28^6 := by unfold V; rw [det_smul,det_one,mul_one,Fintype.card_fin]
  rw [u,v] at h
  change (U + A * B).det = 28^23 * (V + B * A).det
  linarith only [h]

variable {X : Sq 29} {f : I → J} {s : J → ℤ} {C : Sq 6}

def compressed (s : J → ℤ) (C : Sq 6) : Sq 6 :=
  (28:ℤ) • (1 : Sq 6) + C * diagonal s

def moment (s : J → ℤ) (C : Sq 6) : Sq 6 := diagonal s * compressed s C

theorem Model.det (h : Model X f s C) : X.det^2 = 28^23 * (compressed s C).det := by
  rw [← gram_det,h.gram_eq,Matrix.mul_assoc,
    sylvester (inc f) (C*(inc f)ᵀ),Matrix.mul_assoc,inc_gram,h.counts]
  rfl

theorem Model.square (h : Model X f s C) :
    ∃ q : ℤ, 28 * (compressed s C).det = q^2 ∧ X.det = 28^11 * q := by
  have e : X.det^2 = ((28:ℤ)^11)^2 * (28 * (compressed s C).det) := by
    rw [h.det]
    ring
  have d : ((28:ℤ)^11)^2 ∣ X.det^2 := by rw [e]; exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := (Int.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp d
  rw [hq,mul_pow] at e
  exact ⟨q,mul_left_cancel₀ (show ((28:ℤ)^11)^2 ≠ 0 by decide) e.symm,hq⟩

theorem Model.lower (h : Model X f s C) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    734003200 ≤ (compressed s C).det := by
  have p : (1188957517256767569920:ℤ) ≤ |X.det| := by rw [← Int.natCast_natAbs];omega
  have k := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1188957517256767569920) p 2
  rw [sq_abs,h.det] at k
  linarith only [k]

theorem Model.mom (h : Model X f s C) :
    (inc f)ᵀ * gram X * inc f = moment s C := by
  rw [h.gram_eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,inc_gram,
    Matrix.mul_assoc,inc_gram,h.counts,moment,compressed,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_assoc]

theorem moment_det (s : J → ℤ) (C : Sq 6) :
    (moment s C).det = (∏ i, s i) * (compressed s C).det := by
  rw [moment,Matrix.det_mul,Matrix.det_diagonal]

theorem moment_diag (s : J → ℤ) (C : Sq 6) (i : J) (d : C i i = 1) :
    moment s C i i = s i * (28+s i) := by
  rw [moment,Matrix.diagonal_mul,compressed,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one,Matrix.mul_diagonal,d,one_mul]

theorem moment_off (s : J → ℤ) (C : Sq 6) {i j : J} (ne : i ≠ j) :
    moment s C i j = s i * s j * C i j := by
  rw [moment,Matrix.diagonal_mul,compressed,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply_ne ne,smul_eq_mul,mul_zero,zero_add,Matrix.mul_diagonal]
  ring

end Six29
