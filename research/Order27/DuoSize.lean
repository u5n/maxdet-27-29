import Order27.DuoEnergy

/-! # A cleared Schur determinant in terms of the joint counts -/
namespace Order27.Duo
open Extensions (Ordinary digits)
open Forced (Core P M d z form diff_sq)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {o : Bool} {s : ℕ}

def edge (o : Bool) := if o then (3:ℚ) else -1

abbrev X (L : List ℕ) (x : Fin L.sum → ℚ) := diag (P L) (M L) L (digits L x)
abbrev C (L : List ℕ) (x y : Fin L.sum → ℚ) :=
  encoded (P L) (M L) L (Four.digits L (code x y))

theorem mixed_square (c : Core L) (a : Ordinary x) (b : Ordinary y) (o : Bool) :
    (square (P L) (M L) (X L x) (X L y) (C L x y) o : ℚ) =
      16*(z (P L) (M L):ℚ)^2*(edge o-form L x y)^2 := by
  rw [square,Nat.cast_pow,diff_sq]
  unfold X C
  cases o <;> simp only [edge,left,right,ite_true,ite_false,Bool.false_eq_true,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,code_eq c a b,diag_eq c a,diag_eq c b]
    <;> ring

theorem short_diag (c : Core L) (a : Ordinary x) (h : form L x x < 27) :
    ((27*z (P L) (M L)-X L x:ℕ):ℚ) = (z (P L) (M L):ℚ)*(27-form L x x) := by
  have lt := mul_lt_mul_of_pos_left h c.z_pos
  rw [← diag_eq c a,mul_comm _ (27:ℚ)] at lt
  have le : X L x ≤ 27*z (P L) (M L) := by exact_mod_cast lt.le
  rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,X,diag_eq c a]
  ring

theorem size_eq (c : Core L) (a : Ordinary x) (b : Ordinary y)
    (h : form L x x < 27) (j : form L y y < 27)
    (pos : 0 < score 27 (form L x x) (form L y y) (form L x y) (edge o)) :
    (sizeAt (P L) (M L) (X L x) (X L y) (C L x y) o:ℚ) =
      16*(z (P L) (M L):ℚ)^2*(d (P L) (M L):ℚ) *
        score 27 (form L x x) (form L y y) (form L x y) (edge o) := by
  have le : square (P L) (M L) (X L x) (X L y) (C L x y) o ≤
      16*(27*z (P L) (M L)-X L x)*(27*z (P L) (M L)-X L y) := by
    apply Nat.cast_le (α:=ℚ) |>.mp
    rw [mixed_square c a b,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      short_diag c a h,short_diag c b j]
    unfold score at pos
    linarith only [mul_nonneg (sq_nonneg (z (P L) (M L):ℚ)) pos.le]
  rw [sizeAt,Nat.cast_mul,Nat.cast_sub le,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    short_diag c a h,short_diag c b j,mixed_square c a b,score]
  ring

theorem hit_of (c : Core L) (a : Ordinary x) (b : Ordinary y)
    (h : form L x x < 27) (j : form L y y < 27)
    (pos : 0 < score 27 (form L x x) (form L y y) (form L x y) (edge o))
    (big : 16*(s:ℚ) ≤ (d (P L) (M L):ℚ) *
      score 27 (form L x x) (form L y y) (form L x y) (edge o)) :
    Hit s (P L) (M L) L (Four.digits L (code x y)) o := by
  unfold Hit
  rw [(joint_digits a b).1,(joint_digits a b).2,meets,decide_eq_true_eq]
  have u := mul_le_mul_of_nonneg_left big (sq_nonneg (z (P L) (M L):ℚ))
  have ge : 256*(s:ℚ)*(z (P L) (M L):ℚ)^2 ≤
      (sizeAt (P L) (M L) (X L x) (X L y) (C L x y) o:ℚ) := by
    rw [size_eq c a b h j pos]
    linarith only [u]
  exact_mod_cast ge

end Order27.Duo
