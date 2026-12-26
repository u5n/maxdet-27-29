import Order27.ThreeNat

/-! # Finite certificates for a sign character on nonzero residues

A supplied bit must be multiplicative and must change under negation.
The test also verifies that products of nonzero residues remain nonzero.
This suffices for the diagonal invariant with values in Fin 4. -/
namespace Order27.Local

def valid (p : ℕ) (bit : ℕ → Bool) :=
  (List.range p).all fun a => (List.range p).all fun b =>
    if a = 0 ∨ b = 0 then true else
    decide (a*b%p ≠ 0 ∧ bit (a*b%p) = (bit a ^^ bit b) ∧
      ((a+b)%p = 0 → bit b = !(bit a)))

structure Character where
  p : ℕ
  bit : ℕ → Bool
  gt : 1 < p
  ok : valid p bit = true

def eleven : Character :=
  ⟨11,fun n => decide (n ∈ [2,6,7,8,10]),by decide,by decide +kernel⟩

def three : Character :=
  ⟨3,fun n => decide (n = 2),by decide,by decide +kernel⟩

namespace Character
variable (B : Character)
variable {u v : ℕ}

theorem pos : 0 < B.p := lt_trans (by decide : 0 < 1) B.gt

theorem pair (hu : ¬ B.p ∣ u) (hv : ¬ B.p ∣ v) :
    ¬ B.p ∣ u*v ∧ B.bit (u*v%B.p) = (B.bit (u%B.p) ^^ B.bit (v%B.p)) ∧
      (B.p ∣ u+v → B.bit (v%B.p) = !(B.bit (u%B.p))) := by
  have s := List.all_eq_true.mp B.ok (u%B.p) (List.mem_range.mpr (Nat.mod_lt _ B.pos))
  have t := List.all_eq_true.mp s (v%B.p) (List.mem_range.mpr (Nat.mod_lt _ B.pos))
  have h : ¬ (u%B.p = 0 ∨ v%B.p = 0) :=
    fun e => e.elim (fun z => hu (Nat.dvd_of_mod_eq_zero z)) (fun z => hv (Nat.dvd_of_mod_eq_zero z))
  rw [ite_eq_right h,decide_eq_true_eq,← Nat.mul_mod,← Nat.add_mod] at t
  simpa only [Nat.dvd_iff_mod_eq_zero] using t

theorem first_residue (hu : ¬ B.p ∣ u) (v : ℕ) : ¬ B.p ∣ u+B.p*v := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left]
  exact fun e => hu (Nat.dvd_of_mod_eq_zero e)

end Character
end Order27.Local
