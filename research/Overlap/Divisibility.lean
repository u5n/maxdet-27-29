import Overlap.Main

/-!
# Determinant divisibility from a rank bound

This is the multilinear row expansion behind the formula for the
characteristic polynomial by principal minors. We keep the scalar d
in the ground ring and use only the vanishing above the rank.
-/
namespace Overlap
open Matrix Exact Fibre
variable {n : ℕ}

/-- A principal minor larger than the rational rank vanishes already
over the integers. -/
theorem vanish (A : Sq n) (s : SetN n) (h : (rat A).rank < s.card) :
    vol A s = 0 := by
  by_contra neq
  have nz : ((rat A).submatrix (ix (s:=s)) ix).det ≠ 0 := by
    rw [← cast_minor]
    exact_mod_cast neq
  have le := (rat A).rank_submatrix_le (ix (s:=s)) (ix (s:=s))
  rw [rank_of_det_ne_zero nz,Fintype.card_coe] at le
  exact h.not_ge le

/-- Block triangular form of one row choice in the expansion. -/
theorem chosen (A : Sq n) (d : ℤ) (s : SetN n) :
    (Matrix.of (s.piecewise A (d • (1 : Sq n)))).det = vol A s * d^(n-s.card) := by
  let e := Equiv.sumCompl (fun i => i ∈ s)
  let M : Sq n := Matrix.of (s.piecewise A (d • (1 : Sq n)))
  let T := {i : Fin n // i ∉ s}
  have size : Fintype.card T = n - s.card := by
    have k := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at k
    change s.card + Fintype.card T = n at k
    omega
  have blocks : M.submatrix e e = fromBlocks
      (A.submatrix (ix (s:=s)) ix)
      (A.submatrix (ix (s:=s)) (@Subtype.val (Fin n) (fun i => i ∉ s)))
      0 (d • (1 : Matrix T T ℤ)) := by
    ext (i|i) (j|j) <;> dsimp [M,e]
    · simp only [Finset.piecewise,ite_eq_left i.property]
    · simp only [Finset.piecewise,ite_eq_left i.property]
    · simp only [Finset.piecewise,ite_eq_right i.property,Matrix.smul_apply,
        Matrix.one_apply_ne (show i.val ≠ j.val from fun h => i.property (h ▸ j.property)),
        smul_zero]
    simp only [Finset.piecewise,ite_eq_right i.property,Matrix.smul_apply,Matrix.one_apply,
      Subtype.ext_iff,smul_eq_mul]
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self e,blocks,det_fromBlocks_zero₂₁,det_smul,det_one,mul_one,size]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem shift_dvd (A : Sq n) (d : ℤ) (k : ℕ) (h : (rat A).rank ≤ n - k) (hk : k ≤ n) :
    d^k ∣ (A + d • (1 : Sq n)).det := by
  let D := (detRowAlternating : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ)
  change d^k ∣ D ((fun i => A i) + (fun i => (d • (1 : Sq n)) i))
  rw [D.map_add_univ]
  apply Finset.dvd_sum
  intro s _
  change d^k ∣ (Matrix.of (s.piecewise A (d • (1 : Sq n)))).det
  rw [chosen]
  by_cases large : (rat A).rank < s.card
  · rw [vanish A s large,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right (pow_dvd_pow d (by omega : k ≤ n-s.card)) _

theorem gram_dvd {X : Sq n} {d : ℤ} {k : ℕ}
    (h : (rat (shift (gram X) d)).rank ≤ n - k) (hk : k ≤ n) :
    d ^ k ∣ X.det ^ 2 := by
  have e : shift (gram X) d + d • (1 : Sq n) = gram X := by
    ext i j
    simp only [Matrix.add_apply,shift,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero,sub_add_cancel]
  have w := shift_dvd (shift (gram X) d) d k h hk
  rw [e,gram_det] at w
  exact w

theorem gram_half {X : Sq n} {d : ℤ} {k : ℕ}
    (h : (rat (shift (gram X) d)).rank ≤ n - 2 * k) (hk : 2 * k ≤ n) :
    d ^ k ∣ X.det := by
  apply (Int.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul,mul_comm k 2]
  exact gram_dvd h hk

end Overlap
