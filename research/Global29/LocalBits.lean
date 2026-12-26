import Global29.LocalTag
import Global29.LocalDeadKernel

/-!
# Soundness of the allowed unit masks, including both square skips
-/
namespace Global29
open Upper29 Global27

def sumMarks (C : Witt) (W : ℕ) (xs : List Line) :=
  (xs.map (fun l => C.eval (W/l.cost.toNat))).sum

def pass (C : Witt) (p : Page) (e : ℕ) :=
  sumMarks C p.W.toNat p.lines + C.eval (p.D.toNat*e) + C.eval e = 0

private theorem skip {C : Witt} {p : Page} {e z : ℕ} (pos : 0 < e)
    (pd : 0 < p.D.toNat) (div : e%(z*z)=0) (h : pass C p e) :
    pass C p (e/(z*z)) := by
  have eq : e/(z*z)*z^2=e := by rw [sq]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero div)
  have hz : 0 < z := Nat.pos_of_ne_zero (fun a => by rw [a] at eq;simp at eq;omega)
  have he : 0 < e/(z*z) := Nat.pos_of_ne_zero (fun a => by rw [a] at eq;simp at eq;omega)
  unfold pass at *
  rw [← C.scale (Nat.mul_pos pd he) hz,← C.scale he hz,Nat.mul_assoc,eq]
  exact h

namespace Valve
variable {p : Page} {v : Valve} {C : Witt} {e a W : ℕ} {xs : List Line}

theorem Link.sum (c : Link a C) (h : marks a W xs < 1000) :
    (sumMarks C W xs).val = marks a W xs%4 := by
  induction xs with
  | nil => simp [sumMarks,marks]
  | cons x xs ih =>
    rw [marks] at h
    change (C.eval (W/x.cost.toNat)+sumMarks C W xs).val = _
    rw [Fin.val_add,marks,c.tag_eval (by omega),ih (by omega)]
    omega

private theorem scan_ok (c : Link v.prime C) (dx : (peel v.prime p.D.toNat 160).2 ≠ 0)
    (lm : marks v.prime p.W.toNat p.lines < 1000)
    (masks : ∀ r < modulus v.prime, r % v.prime ≠ 0 →
      v.admits (marks v.prime p.W.toNat p.lines) (peel v.prime p.D.toNat 160).1
        (peel v.prime p.D.toNat 160).2 0 r = true ∧
      v.admits (marks v.prime p.W.toNat p.lines) (peel v.prime p.D.toNat 160).1
        (peel v.prime p.D.toNat 160).2 1 r = true)
    (he : 0 < e) (h : pass C p e) :
    (v.evenMask = 0 → v.oddMask ≠ 0) ∧
    scan v.prime e v.evenMask v.oddMask 10 = true := by
  obtain ⟨d,dv⟩ := peeled dx
  obtain ⟨t,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' _ c.prime.ne_one
  let r := u%modulus v.prime
  have small : r < modulus v.prime := Nat.mod_lt _ (by
    unfold modulus;split
    · decide
    exact c.prime.pos)
  have rem : r%v.prime ≠ 0 := by
    rw [show r=u%modulus v.prime from rfl,Nat.mod_mod_of_dvd _ c.step]
    exact fun a => hu (Nat.dvd_of_mod_eq_zero a)
  have m := masks r small rem
  have allowed : v.admits (marks v.prime p.W.toNat p.lines) (peel v.prime p.D.toNat 160).1
      (peel v.prime p.D.toNat 160).2 (t%2) r = true := by
    rcases (show t%2=0 ∨ t%2=1 by omega) with z|z
    · rw [z];exact m.1
    rw [z];exact m.2
  rw [admits,Bool.or_eq_true] at allowed
  rcases allowed with a|a
  · refine ⟨?_,scan_unit c.prime.pos hu a⟩
    intro l r
    simp [l,r] at a
  have bad := congrArg Fin.val h
  change (sumMarks C p.W.toNat p.lines+C.eval (p.D.toNat*(v.prime^t*u))+
    C.eval (v.prime^t*u)).val = 0 at bad
  rw [Fin.val_add,Fin.val_add,c.sum lm,d,mul_mul_mul_comm,← pow_add] at bad
  have ou := c.prime.not_dvd_mul dv hu
  let D := peel v.prime p.D.toNat 160
  have eq1 : (C.eval (v.prime^(D.1+t)*(D.2*u))).val =
      score v.prime (D.1+t%2) (D.2*r) := by
    rw [c.eval _ _ ou]
    apply score_congr (by omega)
    unfold r
    exact (Nat.mul_mod_mod _ _ _).symm
  have eq2 : (C.eval (v.prime^t*u)).val = score v.prime (t%2) r := by
    rw [c.eval _ _ hu]
    exact score_congr (by omega) (Nat.mod_mod _ _).symm
  rw [eq1,eq2] at bad
  rw [bne_iff_ne] at a
  exfalso
  apply a
  change (marks v.prime p.W.toNat p.lines + score v.prime (D.1+t%2) (D.2*r) +
    score v.prime (t%2) r)%4=0
  omega

theorem safe (ok : v.check p = true) (pd : 0 < p.D.toNat) (he : 0 < e)
    (passed : ∀ C : Witt, pass C p e) :
    (v.evenMask=0 → v.oddMask≠0) ∧ v.allow e = true := by
  simp only [check,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,every,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨legal,dx⟩,lm⟩,m⟩ := ok
  obtain ⟨C,c⟩ := known_link legal
  have good := scan_ok (e:=e) c (v:=v) (p:=p) dx lm (fun r hr hu => (m r hr).resolve_left hu)
  refine ⟨(good he (passed C)).1,?_⟩
  simp only [allow]
  split
  · exact (good he (passed C)).2
  split
  · rename_i eq
    have mul : e/(v.jump*v.jump)*(v.jump*v.jump)=e :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero eq)
    have h : 0 < e/(v.jump*v.jump) := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,zero_mul] at mul
      omega
    exact (scan_ok c dx lm (fun r hr hu => (m r hr).resolve_left hu) h (skip he pd eq (passed C))).2
  rfl
end Valve

theorem Screen.approved {s : Screen} {p : Page} {e : ℕ}
    (ok : s.check p = true) (pd : 0 < p.D.toNat) (he : 0 < e)
    (yes : ∀ C : Witt, pass C p e) : s.allow e = true := by
  simp only [allow]
  split
  · rename_i eq
    have mul : e/(s.root*s.root)*(s.root*s.root)=e :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero eq)
    have h : 0 < e/(s.root*s.root) := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,zero_mul] at mul
      omega
    apply List.all_eq_true.mpr
    intro v hv
    exact (v.safe (List.all_eq_true.mp ok v hv) pd h (fun C => skip he pd eq (yes C))).2
  rfl

theorem Screen.not_dead {s : Screen} {p : Page} {e : ℕ}
    (ok : s.check p = true) (pd : 0 < p.D.toNat) (he : 0 < e)
    (yes : ∀ C : Witt, pass C p e) : s.dead = false := by
  apply Bool.eq_false_iff.mpr
  intro dead
  obtain ⟨v,hv,t⟩ := List.any_eq_true.mp dead
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  exact (v.safe (List.all_eq_true.mp ok v hv) pd he yes).1 t.1 t.2

#print axioms Screen.approved
#print axioms Screen.not_dead
end Global29
