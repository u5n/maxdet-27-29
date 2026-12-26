import Exact.Search

/-!
# Orthogonal projections over the rational field

A lower trace bound for two projections sharing a kernel and
monotonicity of the energy of a doubly projected matrix.
-/
namespace Overlap
open Matrix

abbrev Q (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

variable {n : ℕ} {P R S M N : Q n}

structure Projection (P : Q n) : Prop where
  symm : Pᵀ = P
  sq : P * P = P

namespace Projection

theorem reverse (p : Projection P) (r : Projection R) (h : P * R = 0) :
    R * P = 0 := by
  simpa only [transpose_mul,r.symm,p.symm,transpose_zero] using congrArg Matrix.transpose h

theorem minus (p : Projection P) (r : Projection R) (h : P * R = 0) :
    Projection (1 - P - R) := by
  refine ⟨by rw [transpose_sub,transpose_sub,transpose_one,p.symm,r.symm],?_⟩
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
    p.sq,r.sq,h,p.reverse r h]
  abel

theorem sum_squares (A : Q n) : 0 ≤ (Aᵀ * A).trace := by
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun i _ => by
    rw [Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg (A j i)

theorem product (p : Projection P) (r : Projection R) : 0 ≤ (P * R).trace := by
  have h := sum_squares (P * R)
  rw [transpose_mul,p.symm,r.symm,← Matrix.mul_assoc,Matrix.mul_assoc R P,
    p.sq,Matrix.trace_mul_comm,← Matrix.mul_assoc,r.sq,Matrix.trace_mul_comm] at h
  exact h

/-- Both P and S kill the range of R. -/
theorem lower (p : Projection P) (s : Projection S) (r : Projection R)
    (pr : P * R = 0) (sr : S * R = 0) :
    P.trace + S.trace + R.trace ≤ n + (P * S).trace := by
  have h := (p.minus r pr).product (s.minus r sr)
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
    r.sq,pr,s.reverse r sr,Matrix.trace_sub,Matrix.trace_zero,Matrix.trace_one,Fintype.card_fin] at h
  linarith

def energy (P X S : Q n) : ℚ := (P * X * S * Xᵀ).trace

theorem nonneg (p : Projection P) (s : Projection S) (X : Q n) :
    0 ≤ energy P X S := by
  have h := sum_squares (P * X * S)
  rw [transpose_mul,transpose_mul,s.symm,p.symm,Matrix.trace_mul_comm] at h
  simp only [← Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc (P * X) S S,s.sq,Matrix.trace_mul_comm] at h
  simp only [← Matrix.mul_assoc,p.sq] at h
  exact h

theorem mono (m : Projection M) (s : Projection S)
    (mp : Projection (M-P)) (ns : Projection (N-S)) (X : Q n) :
    energy P X S ≤ energy M X N := by
  have h₁ := mp.nonneg s X
  have h₂ := m.nonneg ns X
  simp only [energy,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub] at *
  linarith

end Projection
end Overlap
