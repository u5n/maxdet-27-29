import Global27.TwoBase

/-! # Binary identity at two

The finite checks distinguish unequal valuations from equal valuations.
The possible valuation gaps are encoded by their parity and 2^gap mod 8.
-/
namespace Global27.Two

def exchange (a b c : Code) : Prop :=
  score a + score b = score c + score (mult (mult a b) c)
instance (a b c : Code) : Decidable (exchange a b c) := by unfold exchange;infer_instance

set_option maxHeartbeats 100000000
set_option synthInstance.maxSize 4096

theorem uneven :
    ∀ (t : Fin 8) (l : Bool), admissible t l = true →
    ∀ k : Bool, ∀ u : Fin 8, odd u = true → ∀ v : Fin 8, odd v = true →
    exchange (k,u) (k ^^ l,v) (k,u+t*v) := by decide +kernel

theorem even :
    ∀ (t : Fin 8) (l : Bool), admissible t l = true →
    ∀ k : Bool, ∀ u : Fin 8, odd u = true → ∀ v : Fin 8, odd v = true →
    ∀ w : Fin 8, odd w = true → u+v = t*w →
    exchange (k,u) (k,v) (k ^^ l,w) := by decide +kernel

variable {u v m n e f : ℕ}

theorem less (lt : e < f) (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v) :
    exchange (tag (2^e*u)) (tag (2^f*v)) (tag (2^e*u+2^f*v)) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le lt.le
  have hk : 0 < k := by omega
  have dvd : 2 ∣ 2^k*v := dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') v
  have oddSum : ¬2 ∣ u+2^k*v := by omega
  rw [eq,show 2^e*u+2^(e+k)*v=2^e*(u+2^k*v) by rw [pow_add];ring,
    factor _ hu,factor _ hv,factor _ oddSum,red_add,red_mul,parity_add]
  exact uneven _ _ (allowed _ hk) _ _ (odd_red hu) _ (odd_red hv)

theorem same (e : ℕ) (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v) :
    exchange (tag (2^e*u)) (tag (2^e*v)) (tag (2^e*u+2^e*v)) := by
  obtain ⟨k,w,hw,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : u+v ≠ 0) 2 (by decide)
  have hk : 0 < k := by
    by_contra! z
    rw [show k = 0 by omega,pow_zero,one_mul] at eq
    omega
  have r := congrArg red eq
  rw [red_add,red_mul] at r
  rw [←mul_add,eq,←mul_assoc,←pow_add,factor _ hu,factor _ hv,factor _ hw,parity_add]
  exact even _ _ (allowed _ hk) _ _ (odd_red hu) _ (odd_red hv) _ (odd_red hw) r

theorem relation (hm : 0 < m) (hn : 0 < n) :
    score (tag m) + score (tag n) = score (tag (m+n)) + score (tag (m*n*(m+n))) := by
  rw [tag_mul (Nat.mul_pos hm hn) (add_pos hm hn),tag_mul hm hn]
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  obtain ⟨f,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  rcases lt_trichotomy e f with lt|eq|gt
  · exact less lt hu hv
  · subst f;exact same _ hu hv
  · have comm : ∀ a b : Code, mult a b = mult b a := by decide
    rw [Nat.add_comm,add_comm (score _) (score _),comm (tag (2^e*u)) (tag (2^f*v))]
    exact less gt hv hu

def test : Witt where
  eval n := score (tag n)
  one := by rw [tag,dite_eq_right (by decide)];decide
  scale := fun hm hn => congrArg score (scale hm hn)
  move := fun hm hn => relation hm hn

end Global27.Two
