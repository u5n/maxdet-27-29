import Global29.Defect

/-!
# Equality in both projection inequalities

A rectangle reaching the lower bound for the common rank is a partial
isometry times the square root of the shift, expressed by an integral
cubic relation. Equality in the upper bound removes all omitted terms.
-/
namespace Global29
open Exact Matrix Overlap

variable {n : ℕ} {P S R M N Z : Q n} {q : ℚ}

theorem zero_square_trace {A : Q n} (h : (Aᵀ*A).trace = 0) : A=0 := by
  rw [Matrix.trace] at h
  have pos (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ (Aᵀ*A).diag i := by
    rw [Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg (A j i)
  ext i j
  have col := (Finset.sum_eq_zero_iff_of_nonneg pos).mp h j (Finset.mem_univ _)
  rw [Matrix.diag_apply,Matrix.mul_apply] at col
  have sq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_self_nonneg (A k j))).mp col i (Finset.mem_univ _)
  exact mul_self_eq_zero.mp sq

theorem zero_product (p : Projection P) (s : Projection S) (h : (P*S).trace = 0) : P*S=0 := by
  apply zero_square_trace
  rw [transpose_mul,p.symm,s.symm,← Matrix.mul_assoc,Matrix.mul_assoc S P,
    p.sq,Matrix.trace_mul_comm,← Matrix.mul_assoc,s.sq,Matrix.trace_mul_comm]
  exact h

theorem zero_energy (p : Projection P) (s : Projection S)
    (h : Projection.energy P Z S = 0) : P*Z*S=0 := by
  apply zero_square_trace
  rw [transpose_mul,transpose_mul,s.symm,p.symm,Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (P*Z) S S,s.sq,Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc,p.sq]
  simpa only [Projection.energy,Matrix.mul_assoc] using h

theorem mono_eq (m : Projection M) (s : Projection S)
    (mp : Projection (M-P)) (ns : Projection (N-S))
    (eq : Projection.energy P Z S = Projection.energy M Z N) :
    P*Z*S = M*Z*N := by
  have h₁ := mp.nonneg s Z
  have h₂ := m.nonneg ns Z
  have sum : Projection.energy (M-P) Z S + Projection.energy M Z (N-S) = 0 := by
    simp only [Projection.energy,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub] at eq ⊢
    linarith only [eq]
  have a := zero_energy mp s (Z:=Z) (by linarith only [sum,h₁,h₂])
  have b := zero_energy m ns (Z:=Z) (by linarith only [sum,h₁,h₂])
  rw [Matrix.sub_mul,Matrix.sub_mul,sub_eq_zero] at a
  rw [Matrix.mul_sub,sub_eq_zero] at b
  exact a.symm.trans b.symm

theorem commute_lower (p : Projection P) (s : Projection S) (r : Projection R)
    (pr : P*R=0) (sr : S*R=0)
    (eq : P.trace + S.trace + R.trace = n + (P*S).trace) :
    P*S=S*P := by
  have z : ((1-P-R)*(1-S-R)).trace=0 := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      r.sq,pr,s.reverse r sr,Matrix.trace_sub,Matrix.trace_zero,Matrix.trace_one,Fintype.card_fin]
    linarith only [eq]
  have x := zero_product (p.minus r pr) (s.minus r sr) z
  have y := (p.minus r pr).reverse (s.minus r sr) x
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,r.sq,pr,sr,
    p.reverse r pr,s.reverse r sr] at x y
  linear_combination (norm:=abel) x - y

theorem saturated (pos : 0<q) (p : Projection P) (s : Projection S)
    (h : P*delta Z q=0) (k : S*delta Zᵀ q=0)
    (eq : Projection.energy P Z S = q*(P.trace+S.trace+(delta Z q).rank-n)) :
    (P*Z*S)*(P*Z*S)ᵀ*(P*Z*S) = q • (P*Z*S) := by
  obtain ⟨R,r,t,z⟩ := projector (delta Z q)
  have low : P.trace + (send Z q S).trace + R.trace =
      n + (P*send Z q S).trace := by
    rw [t,send_trace pos k,send,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    apply mul_left_cancel₀ pos.ne'
    rw [mul_add q (n:ℚ),← mul_assoc q q⁻¹,mul_inv_cancel₀ pos.ne',one_mul]
    simp only [Projection.energy,Matrix.mul_assoc] at eq ⊢
    linarith only [eq]
  have swap := commute_lower p (send_proj s pos k) r (z _ h) (z _ (send_kills k)) low
  rw [send,Matrix.mul_smul,Matrix.smul_mul] at swap
  have comm : P*(Z*S*Zᵀ) = (Z*S*Zᵀ)*P := by
    simpa only [smul_inv_smul₀ pos.ne'] using congrArg (fun M : Q n => q • M) swap
  have small : (P*Z*S)*(P*Z*S)ᵀ = P*(Z*S*Zᵀ) := by
    rw [transpose_mul,transpose_mul,p.symm,s.symm]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (P*Z) S S,s.sq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z S,← Matrix.mul_assoc (Z*S),← Matrix.mul_assoc P,comm,
      Matrix.mul_assoc,p.sq]
    rw [← comm,Matrix.mul_assoc Z]
  rw [small,Matrix.mul_assoc P,← Matrix.mul_assoc (Z*S*Zᵀ) (P*Z),
    ← Matrix.mul_assoc _ P Z,← comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Zᵀ Z S,← Matrix.mul_assoc S,eigen k,Matrix.smul_mul,s.sq,
    Matrix.mul_smul,Matrix.mul_smul]
  rw [Matrix.mul_smul,← Matrix.mul_assoc,p.sq]

#check saturated
#print axioms saturated
end Global29
