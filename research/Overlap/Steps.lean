import Overlap.Divisibility
import Upper29.Result

/-!
# Discrete restrictions at order 29

Both large classes and low rank force powers of seven into the
determinant. Combining them with the unconditional upper threshold
gives a short list of possible multiples, including a three-value
list when both twin classes have size at least 21.
-/
namespace Overlap
open Matrix Exact Fibre

variable {X : Sq 29}
noncomputable abbrev rank29 (X : Sq 29) := (rat (shift (gram X) 28)).rank

theorem exact_factor (s : Signs X) {k : ℕ} (seven : (7:ℤ)^k ∣ X.det) :
    2^28 * 7^k ∣ X.det.natAbs := by
  obtain ⟨a,ha⟩ := sign_dvd s
  obtain ⟨b,hb⟩ := seven
  have cop : Nat.Coprime (2^28) (7^k) := (by decide : Nat.Coprime (2^28) 7).pow_right k
  apply cop.mul_dvd_of_dvd_of_dvd
  · exact ⟨a.natAbs,by rw [ha,Int.natAbs_mul];rfl⟩
  exact ⟨b.natAbs,by rw [hb,Int.natAbs_mul,Int.natAbs_pow];rfl⟩

theorem rank_five (s : Signs X) (r : rank29 X ≤ 5) :
    2^28 * 7^12 ∣ X.det.natAbs := by
  have d : (28:ℤ)^12 ∣ X.det := gram_half (k:=12) (d:=28) r (by decide)
  exact exact_factor s ((pow_dvd_pow_of_dvd (by decide : (7:ℤ) ∣ 28) 12).trans d)

theorem rank_four (s : Signs X) (r : rank29 X ≤ 4) :
    2^28 * 7^13 ∣ X.det.natAbs := by
  have p : (28:ℤ)^25 ∣ X.det^2 := gram_dvd (k:=25) (d:=28) r (by decide)
  have h : (7:ℤ)^25 ∣ X.det^2 :=
    (pow_dvd_pow_of_dvd (by decide : (7:ℤ) ∣ 28) 25).trans p
  have d : (7:ℤ)^12 ∣ X.det := by
    apply (Int.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    exact dvd_trans (by decide : ((7:ℤ)^12)^2 ∣ (7:ℤ)^25) h
  obtain ⟨z,hz⟩ := d
  have a : (7:ℤ) ∣ z^2 := by
    rw [hz,mul_pow,show (7:ℤ)^25 = ((7:ℤ)^12)^2 * 7 from rfl] at h
    exact (mul_dvd_mul_iff_left (show ((7:ℤ)^12)^2 ≠ 0 by decide)).mp h
  have q : (7:ℤ) ∣ z := by
    have pr : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
    exact pr.dvd_of_dvd_pow a
  apply exact_factor s
  rw [hz,pow_succ]
  exact mul_dvd_mul_left _ q

theorem twenty_one (s : Signs X) {F T : SetN 29}
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (la : 21 ≤ F.card) (lb : 21 ≤ T.card) : rank29 X ≤ 4 := by
  have := smaller s hf ht (by decide : 0 < 21) (by decide : 0 < 21) la lb
  unfold rank29
  omega

theorem list_three (s : Signs X) (r : rank29 X ≤ 4)
    (high : 1188957517256767569920 ≤ X.det.natAbs) :
    X.det.natAbs = 2^28 * 322 * 7^12 ∨
    X.det.natAbs = 2^28 * 329 * 7^12 ∨
    X.det.natAbs = 2^28 * 336 * 7^12 := by
  obtain ⟨k,h⟩ := rank_four s r
  have lim := Upper29.strict X s
  rw [h] at lim high ⊢
  omega

theorem list_twenty_three (s : Signs X) (r : rank29 X ≤ 5)
    (high : 1188957517256767569920 ≤ X.det.natAbs) :
    ∃ q : ℕ, 320 ≤ q ∧ q < 343 ∧ X.det.natAbs = 2^28 * q * 7^12 := by
  obtain ⟨q,h⟩ := rank_five s r
  have lim := Upper29.strict X s
  rw [h] at lim high
  exact ⟨q,by omega,by omega,by rw [h];ring⟩

theorem record (s : Signs X) (value : X.det.natAbs = 1188957517256767569920) :
    5 ≤ rank29 X := by
  by_contra! h
  obtain a|a|a := list_three s (by omega) value.ge <;> omega

theorem record_twins (s : Signs X) (value : X.det.natAbs = 1188957517256767569920)
    {F T : SetN 29} (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T) :
    F.card ≤ 20 ∨ T.card ≤ 20 := by
  by_contra! h
  have := record s value
  have := twenty_one s hf ht h.1 h.2
  omega

#check list_three
#print axioms list_three
#print axioms list_twenty_three
#print axioms record_twins

end Overlap
