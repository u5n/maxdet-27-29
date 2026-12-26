import Order27.ExtensionDet
import Order27.FourEnergy
import Order27.FourWalk

/-! # The cleared determinant identity for arbitrary four-letter profiles -/
namespace Order27.Four
open Matrix Exact.Blocks
open Extensions (gross penalty penalty_cast denom)

def signed (p w a b : ℕ) : ℚ :=
  (4*p-(w:ℚ))*(648*p-6*(w:ℚ)-a) - 6*(4*b-5*(w:ℚ))^2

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
  have e : (penalty (5*w) b:ℚ) = 6*(4*b-5*(w:ℚ))^2 := by
    rw [penalty_cast]
    push_cast
    rfl
  have n : penalty (5*w) b ≤ gross p w a := by
    have l : (penalty (5*w) b:ℚ) ≤ gross p w a := by
      rw [e,g]
      exact (sub_pos.mp pos).le
    exact_mod_cast l
  rw [net,Nat.cast_sub n,g,e,signed]

variable {L : List ℕ} {x : Fin L.sum → ℚ}

theorem det_formula (valid : fits 26 L = true) (size : L.sum = 26) (h : Letters x) :
    let p := prodPart 6 L
    let ts := digits L x
    96*p*(face (model 6 L) x 27).det =
      (4:ℚ)^26 * signed p (partSum 6 L) (energy p L ts) (occupancy p L ts) := by
  have stat := packed_stats (h:=6) (by decide) valid
  have pd := (realization (h:=6) (by decide) valid (by omega)).1.pd
  obtain ⟨a,b⟩ := packed_data h (denom L)
  dsimp only
  rw [model, face_remove_ones stat.pd pd, stat.det, Fintype.card_fin, signed,
    ← a, ← b, ← stat.inverse_sum,congrArg (fun n : ℕ => (4:ℚ)^n) size]
  ring

theorem cost_square {k : ℕ} (valid : fits 26 L = true) (size : L.sum = 26)
    (h : Letters x) (big : 198087192576 ≤ k)
    (eq : (face (model 6 L) x 27).det = (4:ℚ)^26 * (k:ℚ)^2) :
    costTotal L (digits L x) = 96 * prodPart 6 L * k^2 := by
  have t := det_formula valid size h
  have pp := prod_pos (h:=6) (by decide) L
  have kpos : 0 < k := by omega
  dsimp only at t
  rw [eq,mul_left_comm] at t
  have s := (mul_left_cancel₀ (by positivity) t).symm
  have pos := s.trans_gt (by positivity)
  suffices (costTotal L (digits L x):ℚ) = 96 * prodPart 6 L * (k:ℚ)^2 by exact_mod_cast this
  unfold costTotal
  rw [net_cast (partSum_lt (h:=6) (by decide) valid (by omega)) pos]
  exact s

end Order27.Four
