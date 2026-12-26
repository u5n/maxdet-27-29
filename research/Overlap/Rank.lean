import Overlap.Projection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Rat

/-!
# A rank witness over ℚ

A basis matrix U for the range of A gives the rational orthogonal
projection U (Uᵀ U)⁻¹ Uᵀ. Cyclicity of trace computes its dimension.
No choice of an orthonormal basis or square roots is needed.
-/
namespace Overlap
open Matrix

variable {n : ℕ}

theorem projector (A : Q n) :
    ∃ R : Q n, Projection R ∧ R.trace = A.rank ∧
      ∀ P : Q n, P * A = 0 → P * R = 0 := by
  classical
  let V := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℚ V := Module.finBasis ℚ V
  let L := V.subtype.comp b.equivFun.symm.toLinearMap
  let U := LinearMap.toMatrix' L
  have val (v : Fin A.rank → ℚ) : U *ᵥ v = L v := LinearMap.toMatrix'_mulVec L v
  have inj : Function.Injective U.mulVec := by
    intro v w h
    rw [val,val] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  have pd : (Uᵀ * U).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self U inj
  have d := isUnit_iff_ne_zero.mpr pd.det_pos.ne'
  let B := Uᵀ * U
  have sym : Bᵀ = B := by simp [B]
  have elim : (U * B⁻¹ * Uᵀ) * U = U := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    change U * (B⁻¹ * B) = U
    rw [nonsing_inv_mul _ d,Matrix.mul_one]
  refine ⟨U * B⁻¹ * Uᵀ,⟨?_,?_⟩,?_,?_⟩
  · rw [transpose_mul,transpose_mul,transpose_transpose,transpose_nonsing_inv,sym,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,elim]
  · rw [trace_mul_comm,← Matrix.mul_assoc]
    change (B * B⁻¹).trace = _
    rw [mul_nonsing_inv _ d,trace_one,Fintype.card_fin]
  intro P hit
  have z : P * U = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec,val,Matrix.zero_mulVec]
    have mem : L v ∈ V := (b.equivFun.symm v).property
    obtain ⟨w,hw⟩ := mem
    rw [← hw,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hit,Matrix.zero_mulVec]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,z,Matrix.zero_mul,Matrix.zero_mul]

theorem rank_bound {P S A : Q n} (p : Projection P) (s : Projection S)
    (h₁ : P * A = 0) (h₂ : S * A = 0) :
    P.trace + S.trace + (A.rank : ℚ) ≤ n + (P * S).trace := by
  obtain ⟨R,r,t,z⟩ := projector A
  rw [← t]
  exact p.lower s r (z _ h₁) (z _ h₂)

end Overlap
