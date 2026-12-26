import Order27.TriTest
import Order27.Values

/-! # Three conditional variances, pair minors and the determinant -/
namespace Order27.Tri
open Matrix
open Forced (P M d z Core form)
variable {A : Mat (Fin 3)} {L : List ℕ}

def pairMinor (A : Mat (Fin 3)) (i j : Fin 3) := A i i * A j j - (A i j)^2

theorem minor_pos (a : A.PosDef) {i j : Fin 3} (ij : i ≠ j) :
    0 < pairMinor A i j := by
  let f : Fin 2 → Fin 3 := ![i,j]
  have inj : Function.Injective f := by
    intro k l e
    fin_cases k <;> fin_cases l
    · rfl
    · exact (ij e).elim
    · exact (ij e.symm).elim
    · rfl
  have h := (a.submatrix inj).det_pos
  rw [det_fin_two] at h
  change 0 < A i i*A j j - A i j*A j i at h
  rw [mirror a j i,← sq] at h
  exact h

theorem condense (a : A.PosDef) :
    A 0 0 * A.det = pairMinor A 0 1 * pairMinor A 0 2 -
      (A 0 0*A 1 2 - A 0 1*A 0 2)^2 := by
  rw [det_fin_three,mirror a 1 0,mirror a 2 0,mirror a 2 1]
  unfold pairMinor
  ring

theorem cap01 (a : A.PosDef) : A.det ≤ pairMinor A 0 1 * A 2 2 := by
  apply le_of_mul_le_mul_left _ (a.diag_pos (i:=0))
  rw [condense a]
  have u := mul_nonneg (minor_pos a (by decide : (0:Fin 3) ≠ 1)).le (sq_nonneg (A 0 2))
  unfold pairMinor at u ⊢
  linarith only [u,sq_nonneg (A 0 0*A 1 2 - A 0 1*A 0 2)]

theorem cap02 (a : A.PosDef) : A.det ≤ pairMinor A 0 2 * A 1 1 := by
  apply le_of_mul_le_mul_left _ (a.diag_pos (i:=0))
  rw [condense a]
  have u := mul_nonneg (minor_pos a (by decide : (0:Fin 3) ≠ 2)).le (sq_nonneg (A 0 1))
  unfold pairMinor at u ⊢
  linarith only [u,sq_nonneg (A 0 0*A 1 2 - A 0 1*A 0 2)]

theorem cap12 (a : A.PosDef) : A.det ≤ pairMinor A 1 2 * A 0 0 := by
  apply le_of_mul_le_mul_left _ (a.diag_pos (i:=1))
  rw [det_fin_three,mirror a 1 0,mirror a 2 0,mirror a 2 1]
  have u := mul_nonneg (minor_pos a (by decide : (1:Fin 3) ≠ 2)).le (sq_nonneg (A 0 1))
  unfold pairMinor at u ⊢
  linarith only [u,sq_nonneg (A 1 1*A 0 2 - A 1 2*A 0 1)]

theorem cap3 (a : A.PosDef) : A.det ≤ A 0 0*A 1 1*A 2 2 :=
  (cap01 a).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) a.diag_pos.le)

abbrev Panels (L : List ℕ) := Matrix (Fin L.sum) (Fin 3) ℚ
abbrev Three := Mat (Fin 3)

def corners (L : List ℕ) (X : Panels L) (F : Three) :=
  fromBlocks (model 6 L) X Xᵀ F

noncomputable def scaled (L : List ℕ) (X : Panels L) (F : Three) :=
  (4*(z (P L) (M L):ℚ)) • (F-Xᵀ*(model 6 L)⁻¹*X)

variable {X : Panels L} {F : Three}

theorem scaled_pd (c : Core L) (p : (corners L X F).PosDef) : (scaled L X F).PosDef :=
  ((schur_pd c.pd X F).mp p).smul (mul_pos (by norm_num) c.z_pos)

theorem scaled_entry (X : Panels L) (F : Three) (i j) :
    scaled L X F i j = 4*(z (P L) (M L):ℚ) * (F i j - form L (X.col i) (X.col j)) := by
  unfold scaled
  rw [Matrix.mul_assoc]
  rfl

theorem scaled_det (c : Core L) (size : L.sum = 24) (X : Panels L) (F : Three) :
    64*(4*(z (P L) (M L):ℚ))^3*(corners L X F).det =
      (4:ℚ)^26*(d (P L) (M L):ℚ)*(scaled L X F).det := by
  rw [corners,schur_det c.pd,scaled,det_smul,Fintype.card_fin]
  have h := c.det
  rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at h
  have u := congrArg (· * ((4*(z (P L) (M L):ℚ))^3*(F-Xᵀ*(model 6 L)⁻¹*X).det)) h
  linarith only [u]

theorem shifted_large (c : Core L) (size : L.sum = 24)
    (big : (4:ℚ)^26*third ≤ (corners L X F).det) :
    (limit (P L) (M L):ℚ) ≤ (d (P L) (M L):ℚ)*(scaled L X F).det := by
  have u := mul_le_mul_of_nonneg_left big
    (show (0:ℚ) ≤ 64*(4*(z (P L) (M L):ℚ))^3 by positivity)
  rw [scaled_det c size] at u
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<4^26 by positivity)
  unfold limit
  push_cast
  linarith only [u]

end Order27.Tri
