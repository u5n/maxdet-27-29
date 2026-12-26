import Order27.LocalChar

/-! # Binary Witt relations for any certified residue character -/
namespace Order27.Local.Character
open Three (Code mix sig)
variable (B : Character)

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

theorem relation (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    sig (B.tag m) + sig (B.tag n) = sig (B.tag (m+n)) +
      sig (mix (mix (B.tag m) (B.tag n)) (B.tag (m+n))) := by
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' B.p B.gt.ne'
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' B.p B.gt.ne'
  rcases lt_trichotomy e f with lt|eq|gt
  · rw [B.first _ lt hu]
    exact Three.relation_keep _ _
  · subst f
    rw [← mul_add,B.factor _ hu,B.factor _ hv]
    by_cases a : B.p ∣ u+v
    · rw [(B.pair hu hv).2.2 a]
      exact Three.relation_opposite _ _ _
    rw [B.factor _ a]
    exact (by decide : ∀ k x y z : Bool,
      sig (k,x) + sig (k,y) = sig (k,z) + sig (mix (mix (k,x) (k,y)) (k,z))) _ _ _ _
  · rw [Nat.add_comm,B.first _ gt hv,add_comm (sig _) (sig _)]
    have eq : ∀ x y : Code, mix x y = mix y x := by decide
    rw [eq (B.tag (B.p^e*u)) (B.tag (B.p^f*v))]
    exact Three.relation_keep _ _

end Order27.Local.Character
