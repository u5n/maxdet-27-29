import Order27.PackedEnergy

/-! # Determinant of an ordinary extension as an integer formula

The signed expression works even for a nonpositive extension. Truncated
natural subtraction agrees with it in the positive determinant range.
-/
namespace Order27.Extensions
open Matrix Exact.Blocks

def signed (p w a b : ℕ) : ℚ :=
  (4*p-(w:ℚ))*(648*p-6*(w:ℚ)-a) - 6*(4*b-(w:ℚ))^2

theorem penalty_cast (w b : ℕ) : (penalty w b:ℚ) = 6*(4*b-(w:ℚ))^2 := by
  rcases le_total (4*b) w with h|h
  · rw [penalty,Nat.sub_eq_zero_of_le h,zero_add]
    push_cast [Nat.cast_sub h]
    ring
  · rw [penalty,Nat.sub_eq_zero_of_le h,add_zero]
    push_cast [Nat.cast_sub h]
    ring

theorem net_cast {p w a b : ℕ} (bound : w < 4*p) (pos : 0 < signed p w a b) :
    (net p w a b:ℚ) = signed p w a b := by
  have d : (0:ℚ) < 4*p-(w:ℚ) := sub_pos.mpr (by exact_mod_cast bound)
  have u : (0:ℚ) < 648*p-6*(w:ℚ)-a := by
    unfold signed at pos
    exact pos_of_mul_pos_right
      (lt_of_le_of_lt (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_pos.mp pos)) d.le
  have t : 6*w+a ≤ 648*p := by
    have z : 6*(w:ℚ)+a ≤ 648*p := by linarith only [u]
    exact_mod_cast z
  have g : (gross p w a:ℚ) = (4*p-(w:ℚ))*(648*p-6*(w:ℚ)-a) := by
    rw [gross,Nat.cast_mul,Nat.cast_sub bound.le,Nat.cast_sub (by omega : a ≤ 648*p-6*w),
      Nat.cast_sub (by omega : 6*w ≤ 648*p)]
    push_cast
    rfl
  have n : penalty w b ≤ gross p w a := by
    have e : (penalty w b:ℚ) ≤ gross p w a := by
      rw [penalty_cast,g]
      exact (sub_pos.mp pos).le
    exact_mod_cast e
  rw [net,Nat.cast_sub n,g,penalty_cast,signed]

variable {cap : ℕ} {L : List ℕ} {x : Fin L.sum → ℚ}

theorem det_formula (valid : fits cap L = true) (small : L.sum ≤ 27) (h : Ordinary x) :
    let p := prodPart 6 L
    let ts := digits L x
    96*p*(face (model 6 L) x 27).det =
      (4:ℚ)^L.sum * signed p (partSum 6 L) (energy p L ts) (occupancy p L ts) := by
  have stat := packed_stats (h:=6) (by decide) valid
  have pd := (realization (h:=6) (by decide) valid small).1.pd
  obtain ⟨a,b⟩ := packed_data h (denom L)
  dsimp only
  rw [model, face_remove_ones stat.pd pd, stat.det, Fintype.card_fin, signed,
    ← a, ← b, ← stat.inverse_sum]
  ring

theorem positive_formula (valid : fits cap L = true) (small : L.sum ≤ 27)
    (h : Ordinary x) (pos : 0 < (face (model 6 L) x 27).det) :
    let p := prodPart 6 L
    let ts := digits L x
    96*p*(face (model 6 L) x 27).det =
      (4:ℚ)^L.sum * net p (partSum 6 L) (energy p L ts) (occupancy p L ts) := by
  have t := det_formula valid small h
  have pp := prod_pos (h:=6) (by decide) L
  dsimp only at t ⊢
  rw [t, net_cast (partSum_lt (h:=6) (by decide) valid small)]
  have s := mul_pos (show (0:ℚ) < 96*prodPart 6 L by positivity) pos
  rw [t] at s
  exact pos_of_mul_pos_right s (by positivity)

theorem large_of_det {S : ℕ} (valid : fits 26 L = true) (total : L.sum = 26)
    (h : Ordinary x) (hs : 0 < S)
    (big : (4:ℚ)^26*S ≤ (face (model 6 L) x 27).det) : large S L (digits L x) := by
  have eq := positive_formula valid (by omega) h
    (lt_of_lt_of_le (by positivity) big)
  dsimp only at eq
  rw [congrArg (fun n : ℕ => (4:ℚ)^n) total] at eq
  have up := mul_le_mul_of_nonneg_left big (show (0:ℚ) ≤ 96*prodPart 6 L by positivity)
  rw [eq, mul_left_comm] at up
  have t := le_of_mul_le_mul_left up (by positivity)
  unfold large target
  exact_mod_cast t

end Order27.Extensions
