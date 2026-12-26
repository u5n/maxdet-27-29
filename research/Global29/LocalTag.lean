import Global29.LocalKernel
import Global27.Primes

/-!
# Evaluation of the fifteen four-valued invariants on factored naturals

The generic diagonal invariants come from Global27. The kernel need only
strip a bounded number of prime factors. Verifying a page also verifies
that no diagonal or parent valuation exceeded this limit.
-/
namespace Global29.Valve
open Global27

structure Link (p : ℕ) (C : Witt) : Prop where
  prime : Nat.Prime p
  step : p ∣ modulus p
  eval : ∀ k u : ℕ, ¬ p ∣ u → (C.eval (p^k*u)).val = score p k u

private theorem binary : Link 2 Two.test := by
  refine ⟨by decide,by decide,?_⟩
  intro k u hu
  change (Two.score (Two.tag (2^k*u))).val = _
  rw [Two.factor k hu]
  simp [Two.score,Two.parity,Two.red,score,modulus,Fin.ext_iff]

private theorem odd (B : Residue) (p : Nat.Prime B.p) (n : B.p ≠ 2)
    (neg : B.neg=decide (B.p%4=3)) (bit : B.bit = (bits B.p).testBit) :
    Link B.p B.test := by
  refine ⟨p,by simp [modulus,n],?_⟩
  intro k u hu
  change (Residue.score B.neg (B.tag (B.p^k*u))).val = _
  rw [B.factor k hu]
  simp only [Residue.score,neg,bit,score,modulus,ite_eq_right n,decide_eq_true_eq]
  split <;> first | rfl | split <;> split <;> rfl

theorem known_link {p : ℕ} (ok : known p = true) : ∃ C : Witt, Link p C := by
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,binary⟩
  · exact ⟨_,odd residue3 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue5 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue7 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue11 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue13 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue17 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue19 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue23 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue29 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue31 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue37 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue41 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue43 (by decide) (by decide) (by decide) rfl⟩
  · exact ⟨_,odd residue47 (by decide) (by decide) (by decide) rfl⟩

variable {p n f u k a b : ℕ} {C : Witt}

theorem peeled (h : (peel p n f).2 ≠ 0) :
    n = p^(peel p n f).1*(peel p n f).2 ∧ ¬p ∣ (peel p n f).2 := by
  induction f generalizing n with
  | zero => exact False.elim (h rfl)
  | succ f ih =>
    rw [peel] at h ⊢
    by_cases e : n%p=0
    · simp only [ite_eq_left e] at h ⊢
      obtain ⟨v,t⟩ := ih h
      refine ⟨?_,t⟩
      rw [pow_succ',mul_assoc,← v,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)]
    simp only [ite_eq_right e]
    exact ⟨by simp,fun d => e (Nat.mod_eq_zero_of_dvd d)⟩

theorem Link.tag_eval (c : Link p C) (h : tag p n < 1000) :
    (C.eval n).val = tag p n := by
  have ok : (peel p n 160).2 ≠ 0 := by
    intro e
    simp [tag,e] at h
  obtain ⟨v,t⟩ := peeled ok
  rw [tag,ite_eq_right ok]
  exact (congrArg (fun x => (C.eval x).val) v).trans (c.eval _ _ t)

theorem score_congr {r t : ℕ} (h : k%2=t%2) (g : u%modulus p=r%modulus p) :
    score p k u = score p t r := by
  unfold score
  rw [g,h]

theorem scan_unit {fuel : ℕ} (pos : 0 < p) (hu : ¬p ∣ u)
    (ok : (if k%2=0 then a else b).testBit (u%modulus p) = true) :
    scan p (p^k*u) a b fuel = true := by
  induction k generalizing fuel a b with
  | zero =>
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [pow_zero,one_mul,scan,ite_eq_right (fun e => hu (Nat.dvd_of_mod_eq_zero e))]
      exact ok
  | succ k ih =>
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [pow_succ',mul_assoc,scan,ite_eq_left (Nat.mul_mod_right _ _),
        Nat.mul_div_cancel_left _ pos]
      apply ih
      rcases (show k%2=0 ∨ k%2=1 by omega) with e|e
      · rw [ite_eq_left e]
        rw [ite_eq_right (by omega : (k+1)%2≠0)] at ok
        exact ok
      rw [ite_eq_right (by omega : k%2≠0)]
      rw [ite_eq_left (by omega : (k+1)%2=0)] at ok
      exact ok

#print axioms known_link
end Global29.Valve
