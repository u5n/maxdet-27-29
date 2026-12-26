import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod

/-! # Elementary local invariant at three, integer arithmetic

The two bits of a positive integer record the parity of its 3-adic
valuation and whether its unit is -1 mod 3. The residue in ℤ/4 is zero
at even valuation and ±1 at odd valuation. We prove the binary Witt
relation directly, without a local-field or classification theorem.
-/
namespace Order27.Three

abbrev Code := Bool × Bool
def mix (a b : Code) : Code := (a.1 ^^ b.1, a.2 ^^ b.2)
def sig (a : Code) : Fin 4 := if a.1 then (if a.2 then 3 else 1) else 0

def tag (n : ℕ) : Code :=
  if _h : 0 < n ∧ 3 ∣ n then
    mix (true,false) (tag (n/3))
  else
    (false,decide (n%3=2))
termination_by n
decreasing_by omega

theorem factor_tag (e : ℕ) {u : ℕ} (hu : ¬ 3 ∣ u) :
    tag (3^e*u) = (decide (e%2=1),decide (u%3=2)) := by
  induction e with
  | zero =>
    rw [pow_zero,one_mul,tag,dite_eq_right (fun h => hu h.2)]
    rfl
  | succ e ih =>
    have pos : 0 < u := by omega
    have h : 0 < 3*(3^e*u) ∧ 3 ∣ 3*(3^e*u) := ⟨by positivity, dvd_mul_right _ _⟩
    rw [pow_succ',mul_assoc,tag,dite_eq_left h,Nat.mul_div_cancel_left _ (by decide : 0 < 3),ih]
    apply Prod.ext
    · simp only [mix]
      rw [Nat.add_mod]
      rcases show e%2 = 0 ∨ e%2 = 1 by omega with e0|e1
      · rw [e0]; decide
      · rw [e1]; decide
    · simp [mix]

theorem residue {u : ℕ} (hu : ¬ 3 ∣ u) : u%3=1 ∨ u%3=2 := by omega

theorem tag_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tag (m*n) = mix (tag m) (tag n) := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  have nz : ¬ 3 ∣ (u*v) := Nat.prime_three.not_dvd_mul hu hv
  rw [mul_mul_mul_comm,← pow_add,factor_tag _ nz,factor_tag _ hu,factor_tag _ hv]
  apply Prod.ext
  · simp only [mix]
    rw [Nat.add_mod]
    rcases show e%2 = 0 ∨ e%2 = 1 by omega with a|a <;>
      rcases show f%2 = 0 ∨ f%2 = 1 by omega with b|b <;> rw [a,b] <;> decide
  · simp only [mix]
    rw [Nat.mul_mod]
    rcases residue hu with a|a <;> rcases residue hv with b|b <;> rw [a,b] <;> decide

theorem tag_square {m : ℕ} (hm : 0 < m) : tag (m^2) = (false,false) := by
  rw [sq,tag_mul hm hm]
  simp [mix]

theorem tag_mul_square {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tag (m*n^2) = tag m := by
  rw [tag_mul hm (pow_pos hn 2),tag_square hn]
  simp [mix]

theorem tag_first {e f u : ℕ} (v : ℕ) (lt : e < f) (hu : ¬ 3 ∣ u) :
    tag (3^e*u + 3^f*v) = tag (3^e*u) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt
  have eq : 3^e*u + 3^f*v = 3^e*(u+3*(3^d*v)) := by
    rw [hd, pow_add, pow_succ]
    ring
  have nz : ¬ 3 ∣ u+3*(3^d*v) := by omega
  rw [eq,factor_tag _ nz,factor_tag _ hu]
  have mod3 : (u+3*(3^d*v)) % 3 = u % 3 := by omega
  rw [mod3]

theorem relation_keep (a b : Code) :
    sig a + sig b = sig a + sig (mix (mix a b) a) := by
  exact (by decide : ∀ x y : Code, sig x + sig y = sig x + sig (mix (mix x y) x)) a b

theorem relation_equal (k r : Bool) :
    sig (k,r) + sig (k,r) =
      sig (k,!r) + sig (mix (mix (k,r) (k,r)) (k,!r)) := by
  exact (by decide : ∀ x y : Bool, sig (x,y) + sig (x,y) =
    sig (x,!y) + sig (mix (mix (x,y) (x,y)) (x,!y))) k r

theorem relation_opposite (k r : Bool) (c : Code) :
    sig (k,r) + sig (k,!r) = sig c + sig (mix (mix (k,r) (k,!r)) c) := by
  exact (by decide : ∀ (x y : Bool) (z : Code), sig (x,y) + sig (x,!y) =
    sig z + sig (mix (mix (x,y) (x,!y)) z)) k r c

theorem relation (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    sig (tag m) + sig (tag n) = sig (tag (m+n)) +
      sig (mix (mix (tag m) (tag n)) (tag (m+n))) := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
  rcases lt_trichotomy e f with lt|eq|gt
  · rw [tag_first _ lt hu]
    exact relation_keep _ _
  · subst f
    rw [← mul_add, factor_tag _ hu, factor_tag _ hv]
    by_cases h : u%3 = v%3
    · have nz : ¬ 3 ∣ u+v := by omega
      have inv : decide ((u+v)%3=2) = !(decide (u%3=2)) := by
        rw [Nat.add_mod, ← h]
        rcases residue hu with e|e <;> rw [e] <;> decide
      rw [factor_tag _ nz, inv, ← h]
      exact relation_equal _ _
    · have inv : decide (v%3=2) = !(decide (u%3=2)) := by
        rcases residue hu with a|a <;> rcases residue hv with b|b <;>
          first | omega | (rw [a,b];decide)
      rw [inv]
      exact relation_opposite _ _ _
  · rw [Nat.add_comm, tag_first _ gt hv,add_comm (sig _) (sig _)]
    have eq : ∀ x y : Code, mix x y = mix y x := by decide
    rw [eq (tag (3^e*u)) (tag (3^f*v))]
    exact relation_keep _ _

end Order27.Three
