import Tetra.Sharp
import Six29.Result

/-!
# Two large classes and rank six at the order-29 threshold

This file proves the small-rank and divisibility reductions, the witness,
and the form of the missing branch. The external exhaustive calculation
is separate. No conclusion of that calculation is assumed here.
-/
namespace Joint
open Exact Matrix Fibre Overlap

variable {X : Sq 29}

/-- At rank six there are 23 copies of the shift, hence a twelfth
power of seven in the absolute determinant. -/
theorem rank_six (s : Signs X) (r : rank29 X ≤ 6) :
    2^28 * 7^12 ∣ X.det.natAbs := by
  have p : (28:ℤ)^23 ∣ X.det^2 := gram_dvd (k:=23) (d:=28) r (by decide)
  have h : (7:ℤ)^23 ∣ X.det^2 :=
    (pow_dvd_pow_of_dvd (by decide : (7:ℤ) ∣ 28) 23).trans p
  have d : (7:ℤ)^11 ∣ X.det := by
    apply (Int.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    exact dvd_trans (by decide : ((7:ℤ)^11)^2 ∣ (7:ℤ)^23) h
  obtain ⟨z,hz⟩ := d
  have a : (7:ℤ) ∣ z^2 := by
    rw [hz,mul_pow,show (7:ℤ)^23 = ((7:ℤ)^11)^2 * 7 from rfl] at h
    exact (mul_dvd_mul_iff_left (show ((7:ℤ)^11)^2 ≠ 0 by decide)).mp h
  have q : (7:ℤ) ∣ z := by
    have pr : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
    exact pr.dvd_of_dvd_pow a
  apply exact_factor s
  rw [hz,pow_succ]
  exact mul_dvd_mul_left _ q

def Heavy (X : Sq 29) : Prop :=
  ∃ F : SetN 29, Class (gram X) 28 F ∧ 18 ≤ F.card

def Both (X : Sq 29) : Prop := Heavy X ∧ Heavy Xᵀ

theorem six (s : Signs X) (h : Both X) : rank29 X ≤ 6 := by
  obtain ⟨⟨_,hf,u⟩,⟨_,ht,v⟩⟩ := h
  have := smaller s hf ht (by decide : 0 < 18) (by decide : 0 < 18) u v
  unfold rank29
  omega

/-- In particular, the discrete reduction at 18 is valid without a
normalization assumption. -/
theorem discrete (s : Signs X) (h : Both X) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    4 ≤ rank29 X ∧ rank29 X ≤ 6 ∧ Energy.defect X ≤ 64 ∧
    ∃ q : ℕ, 320 ≤ q ∧ q < 343 ∧ X.det.natAbs = 2^28 * q * 7^12 := by
  have r := six s h
  refine ⟨Tetra.at_least_four s high,r,Energy.budget29 s high,?_⟩
  obtain ⟨q,u⟩ := rank_six s r
  have z := Upper29.strict X s
  rw [u] at high z
  exact ⟨q,by omega,by omega,by rw [u];ring⟩

theorem heavy_model {f : Types29.I → Types29.J}
    (m : Types29.Model X f Types29.s320 Types29.C320) : Heavy X := by
  refine ⟨Types29.members f 0,?_,?_⟩
  · intro j u k v i
    have a : f j = 0 := (Finset.mem_filter.mp u).2
    have b : f k = 0 := (Finset.mem_filter.mp v).2
    have w (z : Fin 29) : shift (gram X) 28 i z = Types29.C320 (f i) (f z) := by
      rw [shift,of_apply,m.gram_eq,Matrix.add_apply,Types29.entry]
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
      ring
    rw [w,w,a,b]
  have a : Types29.sizes f 0 = 18 := by rw [m.counts]; rfl
  unfold Types29.sizes at a
  omega

theorem witness :
    ∃ X : Sq 29, Signs X ∧ Normal X ∧ Both X ∧ X.det.natAbs = 1188957517256767569920 := by
  obtain ⟨X,s,n,a,_,v⟩ := Six29.sharp.2
  obtain ⟨_,_,_,f,g,t⟩ := (Six29.precise s n v.ge).mp (Or.inl (by omega))
  exact ⟨X,s,n,⟨heavy_model t.rows,heavy_model t.cols⟩,v⟩

structure Outstanding (X : Sq 29) (q : ℕ) : Prop where
  signs : Signs X
  normal : Normal X
  heavy : Both X
  rankLower : 4 ≤ rank29 X
  rankUpper : rank29 X ≤ 6
  budget : Energy.defect X ≤ 64
  lower : 320 ≤ q
  upper : q < 343
  value : X.det.natAbs = 2^28 * q * 7^12
  rows : 7 ≤ Six29.rowCount (gram X)
  cols : 7 ≤ Six29.rowCount (gram Xᵀ)

theorem dichotomy (s : Signs X) (n : Normal X) (h : Both X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) :
    (X.det.natAbs = 1188957517256767569920 ∧
      ∃ f g, Types29.SolomonFrame X f g) ∨ ∃ q, Outstanding X q := by
  by_cases few : Six29.Few X
  · obtain ⟨v,_,_,e⟩ := (Six29.precise s n high).mp few
    exact .inl ⟨v,e⟩
  obtain ⟨a,b,c,q,d,e,k⟩ := discrete s h high
  unfold Six29.Few at few
  exact .inr ⟨q,s,n,h,a,b,c,d,e,k,by omega,by omega⟩

#check discrete
#check witness
#check dichotomy
#print axioms rank_six
#print axioms discrete
#print axioms witness
#print axioms dichotomy
end Joint
