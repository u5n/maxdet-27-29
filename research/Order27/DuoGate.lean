import Order27.DuoEnergy

/-! # A necessary arithmetic gate for each pair of high score -/
namespace Order27.Duo
open Extensions (Ordinary digits occupancy)
open Forced (Core P M d z form trunc)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {s : ℕ} {t : ℚ}

theorem truncated_sq (a b : ℕ) : ((a-b:ℕ):ℚ)^2 ≤ ((a:ℚ)-b)^2 := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [Nat.cast_sub h]

theorem half_estimate (c : Core L) (h : Ordinary x) :
    (z (P L) (M L):ℚ)*(27-form L x x) ≤
      (d (P L) (M L):ℚ)*(672*P L-24*M L-(extra (P L) L (digits L x):ℚ)) -
        6*(((4*occupancy (P L) L (digits L x)+4*P L-2*M L:ℕ):ℚ))^2 := by
  have u := truncated_sq (4*occupancy (P L) L (digits L x)+4*P L) (2*M L)
  have a := diag_expanded c h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at u
  rw [mul_sub,a,z]
  push_cast
  linarith only [u]

theorem gate_bound (c : Core L) (a : Ordinary x) (b : Ordinary y) :
    (z (P L) (M L):ℚ)*(54-form L x x-form L y y) ≤
      ↑(d (P L) (M L)*(1344*P L-48*M L-spillTotal (P L) L (Four.digits L (code x y))) -
        6*((4*occupancy (P L) L ((Four.digits L (code x y)).map fst)+4*P L-2*M L)^2+
        (4*occupancy (P L) L ((Four.digits L (code x y)).map snd)+4*P L-2*M L)^2) : ℕ) := by
  obtain ⟨f,g⟩ := joint_digits a b
  rw [spillTotal,f,g]
  apply le_trans _ (trunc _ _)
  let e := extra (P L) L (digits L x) + extra (P L) L (digits L y)
  have u : (1344:ℚ)*P L-48*M L-e ≤ ↑(1344*P L-48*M L-e : ℕ) := by
    apply le_trans _ (trunc _ _)
    have t := trunc (1344*P L) (48*M L)
    push_cast at t
    exact sub_le_sub t le_rfl
  have v := mul_le_mul_of_nonneg_left u c.d_pos.le
  unfold e at v
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at v ⊢
  linarith only [v,half_estimate c a,half_estimate c b]

theorem gate_needed (c : Core L) (a : Ordinary x) (b : Ordinary y)
    (h : form L x x < 27) (j : form L y y < 27)
    (big : 16*(s:ℚ) ≤ (d (P L) (M L):ℚ) *
      score 27 (form L x x) (form L y y) (form L x y) t) :
    64*s*(z (P L) (M L))^2 ≤
      gate (P L) (M L) (spillTotal (P L) L (Four.digits L (code x y)))
        (occupancy (P L) L ((Four.digits L (code x y)).map fst))
        (occupancy (P L) L ((Four.digits L (code x y)).map snd)) := by
  have le : 64*(s:ℚ) ≤ (d (P L) (M L):ℚ)*(54-form L x x-form L y y)^2 := by
    unfold score at big
    linarith only [big,mul_nonneg c.d_pos.le (sq_nonneg (form L x x-form L y y)),
      mul_nonneg c.d_pos.le (sq_nonneg (t-form L x y))]
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg c.z_pos.le (show 0 ≤ 54-form L x x-form L y y by linarith only [h,j]))
      (gate_bound c a b) 2) c.d_pos.le
  rw [mul_pow,mul_left_comm] at cap
  have q := mul_le_mul_of_nonneg_left le (sq_nonneg (z (P L) (M L):ℚ))
  rw [mul_comm _ (64*(s:ℚ))] at q
  unfold gate
  exact_mod_cast q.trans cap

end Order27.Duo
