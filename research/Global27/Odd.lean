import Global27.Witt

/-! # Four-valued Witt test for all odd primes

The sign of -1 is a parameter. For a split sign, a unit of odd
valuation contributes either 0 or 2. Otherwise it contributes 1 or 3.
This extends the criterion at 3 and 11 in Order27.
-/
namespace Global27
open Order27.Three (Code mix)

def valid (p : ℕ) (neg : Bool) (bit : ℕ → Bool) :=
  (List.range p).all fun a => (List.range p).all fun b =>
    if a = 0 ∨ b = 0 then true else
    decide (a*b%p ≠ 0 ∧ bit (a*b%p) = (bit a ^^ bit b) ∧
      ((a+b)%p = 0 → bit b = (bit a ^^ neg)))

structure Residue where
  p : ℕ
  neg : Bool
  bit : ℕ → Bool
  gt : 1 < p
  ok : valid p neg bit = true

namespace Residue
variable (B : Residue)
variable {u v : ℕ}

theorem pos : 0 < B.p := lt_trans (by decide : 0 < 1) B.gt

theorem pair (hu : ¬ B.p ∣ u) (hv : ¬ B.p ∣ v) :
    ¬ B.p ∣ u*v ∧ B.bit (u*v%B.p) = (B.bit (u%B.p) ^^ B.bit (v%B.p)) ∧
      (B.p ∣ u+v → B.bit (v%B.p) = (B.bit (u%B.p) ^^ B.neg)) := by
  have s := List.all_eq_true.mp B.ok (u%B.p) (List.mem_range.mpr (Nat.mod_lt _ B.pos))
  have t := List.all_eq_true.mp s (v%B.p) (List.mem_range.mpr (Nat.mod_lt _ B.pos))
  have h : ¬ (u%B.p = 0 ∨ v%B.p = 0) :=
    fun e => e.elim (fun z => hu (Nat.dvd_of_mod_eq_zero z)) (fun z => hv (Nat.dvd_of_mod_eq_zero z))
  rw [ite_eq_right h,decide_eq_true_eq,← Nat.mul_mod,← Nat.add_mod] at t
  simpa only [Nat.dvd_iff_mod_eq_zero] using t

theorem first_residue (hu : ¬ B.p ∣ u) (v : ℕ) : ¬ B.p ∣ u+B.p*v := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mul_mod_self_left]
  exact fun e => hu (Nat.dvd_of_mod_eq_zero e)

def tag (n : ℕ) : Code :=
  if _h : 0 < n ∧ B.p ∣ n then
    mix (true,false) (tag (n/B.p))
  else
    (false,B.bit (n%B.p))
termination_by n
decreasing_by exact Nat.div_lt_self _h.1 B.gt

theorem factor (e : ℕ) {u : ℕ} (hu : ¬ B.p ∣ u) :
    B.tag (B.p^e*u) = (decide (e%2=1),B.bit (u%B.p)) := by
  induction e with
  | zero =>
    rw [pow_zero,one_mul,tag,dite_eq_right (fun h => hu h.2)]
    rfl
  | succ e ih =>
    have pos : 0 < u := Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero _))
    have hp := B.pos
    have h : 0 < B.p*(B.p^e*u) ∧ B.p ∣ B.p*(B.p^e*u) :=
      ⟨by positivity,dvd_mul_right _ _⟩
    rw [pow_succ',mul_assoc,tag,dite_eq_left h,Nat.mul_div_cancel_left _ hp,ih]
    apply Prod.ext
    · simp only [mix]
      rw [Nat.add_mod]
      rcases show e%2 = 0 ∨ e%2 = 1 by omega with e0|e1
      · rw [e0]; decide
      · rw [e1]; decide
    · simp [mix]

theorem tag_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    B.tag (m*n) = mix (B.tag m) (B.tag n) := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' B.p B.gt.ne'
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' B.p B.gt.ne'
  obtain ⟨nz,z,_⟩ := B.pair hu hv
  rw [mul_mul_mul_comm,← pow_add,B.factor _ nz,B.factor _ hu,B.factor _ hv]
  apply Prod.ext
  · simp only [mix]
    rw [Nat.add_mod]
    rcases show e%2 = 0 ∨ e%2 = 1 by omega with a|a <;>
      rcases show f%2 = 0 ∨ f%2 = 1 by omega with b|b <;> rw [a,b] <;> decide
  · exact z

theorem tag_square {m : ℕ} (hm : 0 < m) : B.tag (m^2) = (false,false) := by
  rw [sq,B.tag_mul hm hm]
  simp [mix]

theorem tag_mul_square {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    B.tag (m*n^2) = B.tag m := by
  rw [B.tag_mul hm (pow_pos hn 2),B.tag_square hn]
  simp [mix]

theorem first {e f u : ℕ} (v : ℕ) (lt : e < f) (hu : ¬ B.p ∣ u) :
    B.tag (B.p^e*u+B.p^f*v) = B.tag (B.p^e*u) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt
  have eq : B.p^e*u+B.p^f*v = B.p^e*(u+B.p*(B.p^d*v)) := by
    rw [hd,pow_add,pow_succ]
    ring
  rw [eq,B.factor _ (B.first_residue hu _),B.factor _ hu,Nat.add_mul_mod_self_left]

def score (neg : Bool) (x : Code) : Fin 4 :=
  if x.1 then
    if neg then (if x.2 then 3 else 1) else (if x.2 then 2 else 0)
  else 0

theorem keep : ∀ (d : Bool) (a b : Code), score d a + score d b =
    score d a + score d (mix (mix a b) a) := by decide

theorem cancel : ∀ (d k x : Bool) (c : Code),
    score d (k,x) + score d (k,x ^^ d) =
    score d c + score d (mix (mix (k,x) (k,x ^^ d)) c) := by decide

theorem common : ∀ d k x y z : Bool,
    score d (k,x) + score d (k,y) =
    score d (k,z) + score d (mix (mix (k,x) (k,y)) (k,z)) := by decide

theorem relation (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    score B.neg (B.tag m) + score B.neg (B.tag n) =
    score B.neg (B.tag (m+n)) + score B.neg (B.tag (m*n*(m+n))) := by
  rw [B.tag_mul (Nat.mul_pos hm hn) (add_pos hm hn),B.tag_mul hm hn]
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' B.p B.gt.ne'
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' B.p B.gt.ne'
  rcases lt_trichotomy e f with lt|eq|gt
  · rw [B.first _ lt hu]
    exact keep _ _ _
  · subst f
    rw [← mul_add,B.factor _ hu,B.factor _ hv]
    by_cases a : B.p ∣ u+v
    · rw [(B.pair hu hv).2.2 a]
      exact cancel _ _ _ _
    rw [B.factor _ a]
    exact common _ _ _ _ _
  · rw [Nat.add_comm,B.first _ gt hv,add_comm (score _ _) (score _ _)]
    have eq : ∀ x y : Code, mix x y = mix y x := by decide
    rw [eq (B.tag (B.p^e*u)) (B.tag (B.p^f*v))]
    exact keep _ _ _

def test : Witt where
  eval n := score B.neg (B.tag n)
  one := by
    have h := B.tag_square (by decide : 0 < 1)
    rw [one_pow] at h
    rw [h]
    rfl
  scale := fun hm hn => congrArg (score B.neg) (B.tag_mul_square hm hn)
  move := fun hm hn => B.relation _ _ hm hn

end Residue
end Global27
