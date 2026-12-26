import Global29.Equality
import Overlap.Consequences

/-!
# Centered projections and integral sign rectangles

A column of ones on the tested set forces every projected vector
to have zero sum. An odd set then costs at least one squared sign
unit in every column before division by the set size.
-/
namespace Global29
open Exact Matrix Overlap

variable {n : ℕ} {U V : SetN n} {X : Sq n} {P S Z B : Q n}

def Anchor (B : Q n) (U : SetN n) : Prop := ∃ k, ∀ i ∈ U, B i k=1

structure Trim (B : Q n) (U : SetN n) (P : Q n) : Prop where
  proj : Projection P
  other : Projection (mask U-P)
  killed : P*B=0
  tr : P.trace=(U.card:ℚ)-(mask U*B).rank
  support : mask U*P=P

theorem getTrim (B : Q n) (U : SetN n) : ∃ P, Trim B U P := by
  obtain ⟨P,p,q,h,t,m⟩ := trimmed B U
  exact ⟨P,p,q,h,t,m⟩

theorem Trim.lives (t : Trim B U P) : P*mask U=P := by
  simpa only [transpose_mul,(mask_proj U).symm,t.proj.symm] using
    congrArg Matrix.transpose t.support

theorem Trim.sums (t : Trim B U P) (a : Anchor B U) (i : Fin n) :
    ∑ j ∈ U, P i j = 0 := by
  obtain ⟨k,h⟩ := a
  have eq : (P*mask U*B) i k = 0 := by rw [t.lives,t.killed,Matrix.zero_apply]
  rw [Matrix.mul_apply] at eq
  simp only [mul_mask,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at eq
  rwa [Finset.sum_congr rfl (fun j hj => by rw [h j hj,mul_one])] at eq

theorem Trim.mean (t : Trim B U P) (a : Anchor B U) : P*average U=0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : j ∈ U
  · simp only [average,Matrix.of_apply,h,and_true,mul_ite,mul_zero,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_mul,t.sums a,
      zero_mul,Matrix.zero_apply]
  simp [average,h]

theorem Trim.centered (t : Trim B U P) (a : Anchor B U) :
    Projection (center U-P) := by
  have e : P*center U=P := by rw [center,Matrix.mul_sub,t.lives,t.mean a,sub_zero]
  have e' : center U*P=P := by
    simpa only [transpose_mul,t.proj.symm,(center_proj U).symm] using
      congrArg Matrix.transpose e
  refine ⟨by rw [transpose_sub,(center_proj U).symm,t.proj.symm],?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(center_proj U).sq,e,e',
    t.proj.sq,sub_self,sub_zero]

theorem sign_sq (s : Signs X) (i j : Fin n) : rat X i j*rat X i j=1 := by
  rcases s i j with h|h <;> simp [rat,h]

theorem odd_sum (s : Signs X) (o : Odd U.card) (j : Fin n) :
    1 ≤ (∑ i ∈ U, X i j)^2 := by
  obtain ⟨t,ht⟩ := o
  have eq (W : SetN n) : ∃ k : ℤ, (∑ i ∈ W, X i j) = W.card - 2*k := by
    induction W using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i W hi ih =>
      obtain ⟨k,hk⟩ := ih
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,hk]
      rcases s i j with h|h
      · exact ⟨k,by omega⟩
      exact ⟨k+1,by omega⟩
  obtain ⟨k,hk⟩ := eq U
  rcases show (∑ i ∈ U, X i j) ≤ -1 ∨ 1 ≤ (∑ i ∈ U, X i j) by omega with neg|pos
  · nlinarith
  nlinarith

theorem avg_proj (U : SetN n) : Projection (average U) := by
  simpa only [center,sub_sub_cancel] using average_proj U

theorem odd_cost_exact (ne : U.Nonempty) (s : Signs X) :
    (U.card:ℚ)*((U.card:ℚ)*V.card - Projection.energy (center U) (rat X) (mask V)) =
      ∑ j ∈ V, (∑ i ∈ U, rat X i j)^2 := by
  rw [← average_cost ne V (rat X),← mask_energy U V (sign_sq s)]
  unfold center Projection.energy
  simp only [Matrix.sub_mul,Matrix.trace_sub,sub_sub_cancel]

theorem odd_upper (s : Signs X) (o : Odd U.card) (V : SetN n) :
    (U.card:ℚ)*Projection.energy (center U) (rat X) (mask V) + V.card ≤
      (U.card:ℚ)*((U.card:ℚ)*V.card) := by
  have eq := odd_cost_exact (V:=V) (Finset.card_pos.mp o.pos) s
  have lo : (V.card:ℚ) ≤ ∑ j ∈ V, (∑ i ∈ U, rat X i j)^2 := by
    have low (j : Fin n) : (1:ℚ) ≤ (∑ i ∈ U, rat X i j)^2 := by
      simp only [rat,Matrix.map_apply,Int.coe_castRingHom]
      exact_mod_cast odd_sum s o j
    simpa using Finset.sum_le_sum (s:=V) (fun j _ => low j)
  linarith only [eq,lo]

theorem rectangle_eq (s : Signs X) (p : Trim B U P)
    {C : Q n} (l : Trim C V S)
    (eq : Projection.energy P (rat X) S = (U.card:ℚ)*V.card) :
    P*rat X*S=mask U*rat X*mask V := by
  apply mono_eq (mask_proj U) l.proj p.other l.other
  rw [eq,mask_energy U V (sign_sq s)]

#check Trim.centered
#check odd_upper
#print axioms odd_upper
end Global29
