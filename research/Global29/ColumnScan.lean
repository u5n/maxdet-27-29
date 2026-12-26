import Global29.ColumnKernel
import Cover.Rays
import Global29.Complement

/-! Exact squares on two arithmetic rays. The iteration count affects
the speed of exclusion only, not soundness. -/
namespace Global29.Column
open Upper29.Cover.Ends

theorem gap_safe (k : ℕ) : gap (k*k) = false := by
  have a := quadratic_of_square (by decide) first_table k
  have b := quadratic_of_square (by decide) second_table k
  simp only [gap,a,b,Bool.not_true,Bool.false_or,decide_eq_false_iff_not]
  generalize estimate (k*k) = z
  rintro (h|h)
  · exact no_gap z k h
  rcases z with _|z
  · omega
  exact no_gap z k h

theorem scan_safe {p Q n z t : ℕ} (ok : scan p Q n z t = true)
    (k j : ℕ) (le : (z+Q*j)^2 ≤ n) (eq : p*(n-(z+Q*j)^2)=k*k) : False := by
  induction t generalizing z j with
  | zero =>
    rw [scan,decide_eq_true_eq] at ok
    rw [sq] at le
    exact ok.not_ge ((Nat.mul_le_mul (by omega) (by omega)).trans le)
  | succ t ih =>
    rw [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with lt|⟨bad,next⟩
    · rw [sq] at le
      exact lt.not_ge ((Nat.mul_le_mul (by omega) (by omega)).trans le)
    cases j with
    | zero =>
      rw [Nat.mul_zero,add_zero,sq] at eq
      rw [eq,gap_safe] at bad
      contradiction
    | succ j =>
      rw [Nat.mul_succ,add_comm (Q*j),← add_assoc] at le eq
      exact ih next j le eq

theorem empty_safe {p Q n r : ℕ} (pp : 0<p) (pq : 0<Q) (x u : ℤ)
    (rem : x%(Q:ℤ) = r) (eq : (p:ℤ)*((n:ℤ)-x^2) = u^2) : empty p Q n r ≠ true := by
  have lt : r<Q := by exact_mod_cast (rem ▸ Int.emod_lt_of_pos x (show 0<(Q:ℤ) by omega) :
    (r:ℤ)<Q)
  have aux {z t : ℕ} (ok : scan p Q n z 10 = true)
      (hx : x^2 = ((z:ℤ)+(Q:ℤ)*t)^2) : False := by
    have bound : x^2 ≤ (n:ℤ) := sub_nonneg.mp
      (nonneg_of_mul_nonneg_right (by rw [eq];exact sq_nonneg _) (show 0<(p:ℤ) by omega))
    have le : (z+Q*t)^2 ≤ n := by
      zify
      exact hx ▸ bound
    refine scan_safe ok u.natAbs t le ?_
    zify
    rw [Int.ofNat_sub le]
    push_cast
    rw [← hx,eq,← sq,sq_abs]
  intro ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  let t := x/(Q:ℤ)
  have e : (r:ℤ)+Q*t=x := rem ▸ Int.emod_add_mul_ediv x Q
  by_cases h : 0≤t
  · apply aux (t:=t.toNat) a
    rw [Int.toNat_of_nonneg h,e]
  apply aux (t:=(-t-1).toNat) b
  rw [Int.ofNat_sub lt.le,Int.toNat_of_nonneg (by omega)]
  rw [show (Q:ℤ)-r+Q*(-t-1) = -x by rw [← e];ring,neg_sq]

theorem strip {p v m u : ℤ} (nz : m≠0) (h : u^2 = (p*m^2)*v) :
    ∃ b : ℤ, p*v=b^2 := by
  obtain ⟨b,hb⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=2) (by decide)).mp
    (show m^2 ∣ u^2 from ⟨p*v,by rw [h];ring⟩)
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  rw [← mul_pow,← hb,h]
  ring

end Global29.Column
