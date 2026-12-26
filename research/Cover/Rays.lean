import Cover.TablesOK
import Cover.Mixing

/-!
# Soundness of the arithmetic exclusion for the mixed minor

The two rays cover all integers in the residue class, with no bound on
the size or direction of the unknown displacement. A fixed recursion
budget is safe because exhaustion requires an exact threshold check.
-/
namespace Upper29.Cover.Ends

theorem quadratic_of_square {m bits : ℕ} (pos : 0 < m) (ok : squareTable m bits = true)
    (k : ℕ) : quadratic m bits (k*k) = true := by
  have h := every_iff.mp ok (k%m) (Nat.mod_lt _ pos)
  simpa only [quadratic,← Nat.mul_mod] using h

theorem no_gap (x y : ℕ) : ¬ (x*x < y*y ∧ y*y < (x+1)*(x+1)) := by
  rintro ⟨lo,hi⟩
  rcases le_or_gt y x with h|h
  · exact lo.not_ge (Nat.mul_le_mul h h)
  exact hi.not_ge (Nat.mul_le_mul h h)

theorem skip_square (k : ℕ) : skip (49*(k*k)) = false := by
  have a := quadratic_of_square (by decide) first_table k
  have b := quadratic_of_square (by decide) second_table k
  simp [skip,a,b,between,no_gap]

variable {D N T z n r : ℕ}

theorem climb_safe (ok : climb D N T z n = true)
    (pd : 0 < D) (k j : ℕ)
    (eq : N = (z+4*D*j)^2 + D*(49*(2^56*(k*k))))
    (hi : T < D*(49*(2^56*(k*k)))) : False := by
  have step : z*z ≤ (z+4*D*j)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  induction n generalizing z j with
  | zero =>
    simp only [climb,decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    rw [climb,Bool.or_eq_true] at ok
    obtain ⟨miss,next⟩ := Bool.and_eq_true_iff.mp (ok.resolve_left (by
      rw [decide_eq_true_eq];omega))
    cases j with
    | zero =>
      rw [Nat.mul_zero,add_zero,sq] at eq
      rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pd,
        Nat.shiftRight_eq_div_pow,mul_left_comm 49,Nat.mul_div_cancel_left _ (by decide),
        skip_square] at miss
      contradiction
    | succ j =>
      refine ih next j ?_ ?_
      · rw [Nat.mul_succ,add_comm (4*D*j),← add_assoc] at eq
        exact eq
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)

theorem rays_safe (ok : rays D N T r = true) (pd : 0 < D) (hr : r < 4*D)
    (k : ℕ) (z t : ℤ) (step : z = r + 4*(D:ℤ)*t)
    (eq : (N:ℤ) = z^2 + (D:ℤ)*(49*(2^56*((k:ℤ)*k))))
    (hi : T < D*(49*(2^56*(k*k)))) : False := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  by_cases pos : 0 ≤ t
  · refine climb_safe a pd k t.toNat ?_ hi
    zify
    rwa [Int.toNat_of_nonneg pos,← step]
  refine climb_safe b pd k (-t-1).toNat ?_ hi
  zify
  rw [Int.ofNat_sub hr.le,Int.toNat_of_nonneg (by omega),eq]
  push_cast
  rw [step];ring

end Upper29.Cover.Ends
