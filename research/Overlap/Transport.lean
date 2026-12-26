import Overlap.Centering
import Overlap.Rank

/-!
# Transporting a column projection to the row side

If the column sum-zero subspace has Gram eigenvalue d > 0, the
transported projection is X S Xᵀ / d. Its dimension is unchanged.
The two row-side projections now have the same annihilator.
-/
namespace Overlap
open Exact Matrix
variable {n : ℕ}

def delta (X : Q n) (d : ℚ) := X * Xᵀ - d • (1 : Q n)

def send (X : Q n) (d : ℚ) (S : Q n) := d⁻¹ • (X * S * Xᵀ)

variable {S X : Q n} {d : ℚ}

theorem eigen (h : S * delta Xᵀ d = 0) : S * (Xᵀ * X) = d • S := by
  rwa [delta,transpose_transpose,Matrix.mul_sub,sub_eq_zero,Matrix.mul_smul,Matrix.mul_one] at h

theorem send_proj (s : Projection S) (dpos : 0 < d) (h : S * delta Xᵀ d = 0) :
    Projection (send X d S) := by
  constructor
  · rw [send,transpose_smul,transpose_mul,transpose_transpose,transpose_mul,s.symm,Matrix.mul_assoc]
  have ux : (X * S * Xᵀ) * X = d • (X * S) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,eigen h,Matrix.mul_smul]
  rw [send,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,ux,
    Matrix.smul_mul,Matrix.mul_assoc X,s.sq,Matrix.smul_mul,inv_smul_smul₀ dpos.ne']

theorem send_kills (h : S * delta Xᵀ d = 0) : send X d S * delta X d = 0 := by
  have ux : (X * S * Xᵀ) * X = d • (X * S) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,eigen h,Matrix.mul_smul]
  rw [send,Matrix.smul_mul,delta,Matrix.mul_sub,← Matrix.mul_assoc,ux,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,sub_self,smul_zero]

theorem send_trace (dpos : 0 < d) (h : S * delta Xᵀ d = 0) :
    (send X d S).trace = S.trace := by
  rw [send,Matrix.trace_smul,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
    eigen h,Matrix.trace_smul,inv_smul_smul₀ dpos.ne']

theorem joint {F T : SetN n} (f : F.Nonempty) (t : T.Nonempty)
    (s : ∀ i j, X i j * X i j = 1) (dpos : 0 < d)
    (hf : center F * delta X d = 0) (ht : center T * delta Xᵀ d = 0) :
    d * (F.card + (T.card:ℚ) + (delta X d).rank) ≤
      d * (n + 2) + F.card * (T.card:ℚ) := by
  have low := rank_bound (center_proj F) (send_proj (center_proj T) dpos ht)
    hf (send_kills ht)
  rw [trace_center f,send_trace dpos ht,trace_center t,
    send,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at low
  have up := center_energy F T s
  rw [Projection.energy] at up
  have p := mul_le_mul_of_nonneg_left low dpos.le
  rw [mul_add d (n:ℚ),← mul_assoc d d⁻¹,mul_inv_cancel₀ dpos.ne',one_mul] at p
  simp only [Matrix.mul_assoc] at up p
  linarith only [up,p]

end Overlap
