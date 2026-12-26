import Order27.DuoCode
import Order27.FourEnergy

/-! # The exact inverse quadratic forms for the two-point search -/
namespace Order27.Duo
open Matrix
open Extensions (Ordinary load occupancy energy digits Counts)
open Forced (z d diff P M Core D form)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {ts : List ℕ} {p : ℕ}

theorem split_cost (h : Counts L ts) :
    energy p L ts = 48*occupancy p L ts + extra p L ts := by
  induction h with
  | nil => rfl
  | @cons r t L ts le _ ih =>
    rw [energy,occupancy,extra,Extensions.cost,load,spill,show r+3-t = r-t+3 by omega,ih]
    ring

theorem code_form (c : Core L) (x y : Fin L.sum → ℚ) :
    form L (code x y) (code x y) = form L x x + 4*form L y y - 4*form L x y := by
  have e : code x y = y+y-x := by
    funext i
    simp only [code,Pi.sub_apply,Pi.add_apply,two_mul]
  rw [e]
  unfold form
  rw [q_sub c.pd,q_add c.pd,q_symm c.pd (y+y) x]
  unfold q
  rw [mulVec_add,dotProduct_add]
  ring

variable (c : Core L)
include c

theorem general_energy (x : Fin L.sum → ℚ) (a b k : ℕ)
    (u : 24*P L*(q (packed 6 L) x x - q (packed 6 L) 1 1) = (a:ℚ))
    (v : (P L:ℚ)*(q (packed 6 L) 1 x + (k:ℚ)*q (packed 6 L) 1 1) = (b:ℚ)) :
    ((d (P L) (M L)*(6*M L+a) + 6*(diff (4*b) (k*M L))^2:ℕ):ℚ) =
      (z (P L) (M L):ℚ)*form L x x := by
  have w : (M L:ℚ) = 4*P L*q (packed 6 L) 1 1 := by
    rw [Forced.cast_M,← c.basic]
    ring
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Forced.diff_sq]
  push_cast
  rw [← u,← v,w,c.cast_d,c.cast_z]
  have h := congrArg (· * D L) (c.unshift x)
  rw [add_mul,div_mul_cancel₀ _ c.positive.ne'] at h
  unfold form
  linarith only [congrArg (· * (P L:ℚ)^2) h]

theorem diag_eq (a : Ordinary x) :
    (diag (P L) (M L) L (digits L x):ℚ) = (z (P L) (M L):ℚ)*form L x x := by
  obtain ⟨u,v⟩ := Extensions.packed_data a (Extensions.denom L)
  have h := general_energy c x _ _ 1 u (by simpa using v)
  rw [one_mul] at h
  exact h

theorem code_eq (a : Ordinary x) (b : Ordinary y) :
    (encoded (P L) (M L) L (Four.digits L (code x y)):ℚ) =
      (z (P L) (M L):ℚ)*(form L x x + 4*form L y y - 4*form L x y) := by
  obtain ⟨u,v⟩ := Four.packed_data (letters a b) (Extensions.denom L)
  rw [← code_form c]
  exact general_energy c (code x y) _ _ 5 u (by simpa using v)

theorem diag_expanded (a : Ordinary x) :
    (z (P L) (M L):ℚ)*form L x x =
    (d (P L) (M L):ℚ)*(24*((M L:ℚ)-P L)+(extra (P L) L (digits L x):ℚ)) +
      6*(4*(occupancy (P L) L (digits L x):ℚ)+4*P L-2*M L)^2 := by
  rw [← diag_eq c a,diag,split_cost (Extensions.digits_valid _ _)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Forced.diff_sq]
  push_cast
  rw [d,Nat.cast_sub c.hM.le]
  push_cast
  ring

end Order27.Duo
