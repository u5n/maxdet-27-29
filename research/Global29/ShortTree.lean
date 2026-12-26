import Global29.ShortObstruct

/-!
# Exhausting the sign choices

A global change of sign in the one-dimensional complement fixes the
phase at the first prime. The second and third primes then have two
relative signs each. An omitted prime has the unique positive phase.
-/
namespace Global29.Short
open Matrix Exact Upper29
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {g : Raw} {D E N word p q r a b c u v w z : ℕ}

theorem pm {H : Ambient (g.mat 27) (edge word) D E N} {s : ℤ}
    (hs : s^2=1) (t : H.Cong p a ∨ H.Cong p (-(a:ℤ))) :
    H.Cong p (s*a) ∨ H.Cong p (s* -(a:ℤ)) := by
  have choice : s=1 ∨ s= -1 := by
    apply or_iff_not_imp_left.mpr
    intro h
    have hz : (s-1)*(s+1)=0 := by rw [mul_comm,← sq_sub_sq,hs];norm_num
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h))
  rcases choice with e|e
  · simpa [e] using t
  simpa [e] using t.symm

theorem impossible (H : Ambient (g.mat 27) (edge word) D E N)
    (sy : (g.mat 27)ᵀ=g.mat 27)
    (check : (units g).all small=true)
    (hm : p*q*r<274877906944)
    (cp : Nat.Coprime p q) (cr : Nat.Coprime (p*q) r)
    (unit : Nat.Coprime (p*q*r) (D*N))
    (div : p*q*r∣E) (simple : Nat.Coprime (p*q*r) (E/(p*q*r)))
    (hp : witness p a D N=true) (hq : witness q b D N=true) (hr : witness r c D N=true)
    (first : ((right D p a u=true ∧ checkRows g word (p*q*r) E u=true) ∧
       right D q b u=true) ∧ right D r c u=true)
    (second : q=1 ∨ ((right D p a v=true ∧ checkRows g word (p*q*r) E v=true) ∧
       left D q b v=true) ∧ right D r c v=true)
    (rest : r=1 ∨ (((right D p a w=true ∧ checkRows g word (p*q*r) E w=true) ∧
       right D q b w=true) ∧ left D r c w=true) ∧
       (((right D p a z=true ∧ checkRows g word (p*q*r) E z=true) ∧
       left D q b z=true) ∧ left D r c z=true)) : False := by
  have pp : H.Cong p a ∨ H.Cong p (-(a:ℤ)) := by
    have f : p.Coprime r := cr.of_dvd_left (dvd_mul_right p q)
    apply H.phases hp (cp.mul_right f) <;> rw [← mul_assoc] <;> assumption
  have pq : H.Cong q b ∨ H.Cong q (-(b:ℤ)) := by
    have f : q.Coprime r := cr.of_dvd_left (dvd_mul_left q p)
    apply H.phases hq (cp.symm.mul_right f) <;> rw [← mul_assoc,mul_comm q p] <;> assumption
  have pr : H.Cong r c ∨ H.Cong r (-(c:ℤ)) := by
    apply H.phases hr cr.symm <;> rw [mul_comm r (p*q)] <;> assumption
  obtain ⟨s,hs,sp⟩ : ∃ s : ℤ, s^2=1 ∧ H.Cong p (s*a) := by
    rcases pp with h|h
    · exact ⟨1,by decide,by simpa using h⟩
    exact ⟨-1,by decide,by simpa using h⟩
  have reject (t : ℕ)
      (h : right D p a t=true ∧ checkRows g word (p*q*r) E t=true)
      (j : H.Root s t q) (k : H.Root s t r) : False :=
    H.obstruct hs (good check hm sy h.2) cp cr
      (unit.of_dvd_right (dvd_mul_right D N)) (H.right_root sp h.1) j k
  by_cases er : H.Cong r (s*c)
  · by_cases eq : H.Cong q (s*b)
    · exact reject u first.1.1 (H.right_root eq first.1.2) (H.right_root er first.2)
    have vq := second.resolve_left (fun eq1 => eq (by rw [eq1];exact H.cong_one _))
    exact reject v vq.1.1 (H.left_root ((pm hs pq).resolve_left eq) vq.1.2)
      (H.right_root er vq.2)
  have t := rest.resolve_left (fun er1 => er (by rw [er1];exact H.cong_one _))
  have nr := (pm hs pr).resolve_left er
  by_cases eq : H.Cong q (s*b)
  · exact reject w t.1.1.1 (H.right_root eq t.1.1.2) (H.left_root nr t.1.2)
  exact reject z t.2.1.1 (H.left_root ((pm hs pq).resolve_left eq) t.2.1.2)
    (H.left_root nr t.2.2)

theorem no_drop (H : Ambient (g.mat 27) (edge word) D (E/(scale g*scale g)) (scale g))
    (sy : (g.mat 27)ᵀ=g.mat 27) (hint : ℕ) : drop g D E word hint ≠ true := by
  intro ok
  unfold drop at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,check⟩,⟨_,hm⟩⟩,cp⟩,cr⟩,unit⟩,div⟩,simple⟩,hp⟩,hq⟩,hr⟩,u⟩,v⟩,w⟩ := ok
  exact impossible H sy check hm cp cr unit (Nat.dvd_of_mod_eq_zero div) simple hp hq hr u v w

end Global29.Short
