import Order27.Tangent
import Order27.Threshold

/-! # Clearing the denominators in the exceptional-edge tests -/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary digits occupancy)

abbrev P (L : List ℕ) := prodPart 6 L
abbrev M (L : List ℕ) := partSum 6 L
abbrev count (L : List ℕ) (x : Fin L.sum → ℚ) := occupancy (P L) L (digits L x)
noncomputable abbrev form (L : List ℕ) (x y : Fin L.sum → ℚ) := q (model 6 L) x y

theorem trunc (a b : ℕ) : (a:ℚ)-b ≤ ↑(a-b) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem diff_sq (a b : ℕ) : (diff a b:ℚ)^2 = ((a:ℚ)-b)^2 := by
  rcases le_total a b with h|h
  · rw [diff,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [diff,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

theorem cast_mass (L : List ℕ) (x : Fin L.sum → ℚ) :
    (count L x:ℚ) = (P L:ℚ)*massOf L x := by
  rw [massOf,mul_div_cancel₀ _ (pp L).ne']

theorem cast_M (L : List ℕ) : (M L:ℚ) = (P L:ℚ)*W L := by
  rw [W,mul_div_cancel₀ _ (pp L).ne']

namespace Core
variable {L : List ℕ} {x y : Fin L.sum → ℚ} (c : Core L)
include c

theorem hM : M L < 4*P L := partSum_lt (h:=6) (by decide) c.valid c.small

theorem det : (model 6 L).det * 4 = (4:ℚ)^L.sum * d (P L) (M L) := by
  rw [mul_comm]
  exact (realization (h:=6) (by decide) c.valid c.small).2

theorem cast_d : (d (P L) (M L):ℚ) = (P L:ℚ)*D L := by
  rw [d,Nat.cast_sub c.hM.le,Nat.cast_mul,Nat.cast_ofNat,cast_M,D]
  ring

theorem cast_scale : (scale (P L) (M L):ℚ) = 5*(P L:ℚ)^2*D L := by
  rw [scale,Nat.cast_mul,c.cast_d]
  push_cast
  ring

theorem cast_base : (base (P L) (M L):ℚ) = scale (P L) (M L) * estimate L := by
  have le : 50*M L ≤ 1592*P L := by have := c.hM;omega
  rw [base,Nat.cast_mul,Nat.cast_sub le,c.cast_scale,estimate]
  push_cast
  rw [c.cast_d,cast_M]
  ring

theorem cast_z : (z (P L) (M L):ℚ) = 24*(P L:ℚ)^2*D L := by
  rw [z,Nat.cast_mul,c.cast_d]
  push_cast
  ring

theorem d_pos : (0:ℚ) < d (P L) (M L) := c.cast_d.trans_gt (mul_pos (pp L) c.positive)

theorem scale_pos : (0:ℚ) < scale (P L) (M L) := by
  rw [c.cast_scale]
  have h : (0:ℚ) < P L := pp L
  have e := c.positive
  positivity

theorem z_pos : (0:ℚ) < z (P L) (M L) := by
  rw [c.cast_z]
  have h : (0:ℚ) < P L := pp L
  have e := c.positive
  positivity

theorem focus_bound (x : Fin L.sum → ℚ) :
    scale (P L) (M L)*individual L x ≤ (focused (P L) (M L) (count L x):ℚ) := by
  unfold focused
  apply le_trans _ (trunc _ _)
  rw [c.cast_base,Nat.cast_mul,Nat.cast_pow,diff_sq]
  push_cast
  rw [cast_mass,cast_M,c.cast_d,individual,c.cast_scale]
  have e := mul_nonneg c.scale_pos.le (extra_nonnegative x)
  rw [c.cast_scale] at e
  have eq : 5*(P L:ℚ)^2*D L * (4*(12*massOf L x-3*W L+2*D L)^2/(5*D L)) =
      4*(12*((P L:ℚ)*massOf L x)+2*((P L:ℚ)*D L)-3*((P L:ℚ)*W L))^2 := by
    have := c.positive
    field_simp
    ring
  linarith only [e,eq]

theorem exact_form (hx : Ordinary x) (e : extra L x = 0) :
    (num (P L) (M L) (count L x):ℚ) = z (P L) (M L) * form L x x := by
  rw [num,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,diff_sq]
  push_cast
  rw [cast_mass,cast_M,c.cast_d,c.cast_z]
  have a := c.single_clear hx
  rw [e] at a
  unfold form
  linarith only [congrArg (fun t : ℚ => (P L:ℚ)^2*t) a]

theorem mixed_form (hx : Ordinary x) (hy : Ordinary y) :
    (4:ℚ)*middle (P L) (M L) (count L x) (count L y) ≤
      z (P L) (M L)*(form L x x+form L y y+2*form L x y) := by
  rw [middle,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,diff_sq]
  push_cast
  rw [cast_mass,cast_mass,cast_M,c.cast_d,c.cast_z]
  have a := mul_le_mul_of_nonneg_left (c.mean_clear hx hy) (sq_nonneg (P L:ℚ))
  unfold form
  linarith only [a]

end Core
end Order27.Forced
