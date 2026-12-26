import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Rational one- and two-point Schur complements

We work over the rationals throughout. The positive-definite Schur criterion is
derived from the semidefinite criterion and the determinant identity.
No assumptions on the signs or arithmetic of the entries are needed here.
-/

namespace Order27
open Matrix

abbrev Mat (ι : Type) := Matrix ι ι ℚ
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {B : Mat ι} {x y : ι → ℚ}

theorem schur_det (h : B.PosDef) (X : Matrix ι κ ℚ) (D : Mat κ) :
    (fromBlocks B X Xᵀ D).det = B.det * (D - Xᵀ * B⁻¹ * X).det := by
  let := h.isUnit.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

theorem schur_pd (h : B.PosDef) (X : Matrix ι κ ℚ) (D : Mat κ) :
    (fromBlocks B X Xᵀ D).PosDef ↔ (D - Xᵀ * B⁻¹ * X).PosDef := by
  let := h.isUnit.invertible
  have ps := PosDef.fromBlocks₁₁ X D h
  rw [conjTranspose_eq_transpose_of_trivial] at ps
  constructor
  · intro pd
    apply (ps.mp pd.posSemidef).posDef_iff_det_ne_zero.mpr
    have pos := pd.det_pos
    rw [schur_det h] at pos
    exact (pos_of_mul_pos_right pos h.det_pos.le).ne'
  · intro pd
    apply (ps.mpr pd.posSemidef).posDef_iff_det_ne_zero.mpr
    rw [schur_det h]
    exact (mul_pos h.det_pos pd.det_pos).ne'

omit [Fintype ι] [DecidableEq ι] in
theorem mirror (h : B.PosDef) (i j : ι) : B i j = B j i := by
  simpa using h.isHermitian.apply j i

noncomputable def q (B : Mat ι) (x y : ι → ℚ) := x ⬝ᵥ B⁻¹ *ᵥ y

theorem q_symm (h : B.PosDef) (x y : ι → ℚ) : q B x y = q B y x := by
  simpa [q] using h.inv.isHermitian.star_dotProduct_mulVec_comm x y

theorem q_nn (h : B.PosDef) (x : ι → ℚ) : 0 ≤ q B x x := by
  simpa [q] using h.inv.posSemidef.dotProduct_mulVec_nonneg x

theorem q_pos (h : B.PosDef) (hx : x ≠ 0) : 0 < q B x x := by
  simpa [q] using h.inv.dotProduct_mulVec_pos hx

theorem q_add (h : B.PosDef) (x y : ι → ℚ) :
    q B (x + y) (x + y) = q B x x + q B y y + 2 * q B x y := by
  have e := q_symm h y x
  unfold q at *
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, e]
  ring

theorem q_sub (h : B.PosDef) (x y : ι → ℚ) :
    q B (x - y) (x - y) = q B x x + q B y y - 2 * q B x y := by
  have e := q_symm h y x
  unfold q at *
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e]
  ring

theorem q_abs (h : B.PosDef) (x y : ι → ℚ) :
    |q B x y| ≤ (q B x x + q B y y) / 2 := by
  have lo := q_nn h (x + y)
  have hi := q_nn h (x - y)
  rw [q_add h] at lo
  rw [q_sub h] at hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def scalar (a : ℚ) : Mat Unit := Matrix.of (fun _ _ => a)

theorem scalar_pd (a : ℚ) : (scalar a).PosDef ↔ 0 < a := by
  constructor
  · intro h
    exact h.diag_pos (i:=())
  · intro h
    have e : scalar a = diagonal (fun _ => a) := by ext ⟨⟩ ⟨⟩; simp [scalar]
    rw [e, posDef_diagonal_iff]
    exact fun _ => h

def face (B : Mat ι) (x : ι → ℚ) (n : ℚ) : Mat (ι ⊕ Unit) :=
  fromBlocks B (replicateCol Unit x) (replicateCol Unit x)ᵀ (scalar n)

theorem face_schur (B : Mat ι) (x : ι → ℚ) (n : ℚ) :
    scalar n - (replicateCol Unit x)ᵀ * B⁻¹ * replicateCol Unit x =
      scalar (n - q B x x) := by
  rw [Matrix.mul_assoc]
  ext ⟨⟩ ⟨⟩
  rfl

theorem face_det (h : B.PosDef) (x : ι → ℚ) (n : ℚ) :
    (face B x n).det = B.det * (n - q B x x) := by
  rw [face, schur_det h, face_schur, det_unique (scalar _)]
  rfl

theorem face_pd (h : B.PosDef) (x : ι → ℚ) (n : ℚ) :
    (face B x n).PosDef ↔ 0 < n - q B x x := by
  rw [face, schur_pd h, face_schur, scalar_pd]

def panel (x y : ι → ℚ) : Matrix ι (Fin 2) ℚ :=
  Matrix.of (fun i => ![x i, y i])

def corner (a b c : ℚ) : Mat (Fin 2) := !![a, b; b, c]

def pair (B : Mat ι) (x y : ι → ℚ) (n z : ℚ) : Mat (ι ⊕ Fin 2) :=
  fromBlocks B (panel x y) (panel x y)ᵀ (corner n z n)

def score (n A C b z : ℚ) := (n - A) * (n - C) - (z - b)^2

theorem corner_pd {a b c : ℚ} (ha : 0 < a) (hd : 0 < a*c - b^2) :
    (corner a b c).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;>
      fin_cases j <;> rfl
  intro v hv
  have vv : 0 < (a*v 0 + b*v 1)^2 + (a*c - b^2) * (v 1)^2 := by
    by_cases h : v 1 = 0
    · have v0 : v 0 ≠ 0 := by
        intro e
        apply hv
        funext i
        fin_cases i <;> assumption
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' v0)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  apply pos_of_mul_pos_right _ ha.le
  simpa only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, corner,
    cons_val_zero, cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one] using
      (show 0 < a * (v 0 * (a * v 0 + b * v 1) + v 1 * (b * v 0 + c * v 1)) by
        linarith only [vv])

theorem pair_schur (h : B.PosDef) (x y : ι → ℚ) (n z : ℚ) :
    corner n z n - (panel x y)ᵀ * B⁻¹ * panel x y =
      corner (n - q B x x) (z - q B x y) (n - q B y y) := by
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact congrArg (z - ·) (q_symm h y x)
  · rfl

theorem pair_det (h : B.PosDef) (x y : ι → ℚ) (n z : ℚ) :
    (pair B x y n z).det = B.det * score n (q B x x) (q B y y) (q B x y) z := by
  rw [pair, schur_det h, pair_schur h, det_fin_two, score, sq]
  rfl

theorem pair_pd (h : B.PosDef) {n z : ℚ} (ha : q B x x < n)
    (hd : 0 < score n (q B x x) (q B y y) (q B x y) z) :
    (pair B x y n z).PosDef := by
  rw [pair, schur_pd h, pair_schur h]
  exact corner_pd (sub_pos.mpr ha) hd

theorem pair_data (h : B.PosDef) {n z : ℚ} (p : (pair B x y n z).PosDef) :
    q B x x < n ∧ q B y y < n ∧ 0 < score n (q B x x) (q B y y) (q B x y) z := by
  have e := p.det_pos
  rw [pair_det h] at e
  rw [pair, schur_pd h, pair_schur h] at p
  exact ⟨sub_pos.mp (p.diag_pos (i:=0)), sub_pos.mp (p.diag_pos (i:=1)),
    pos_of_mul_pos_right e h.det_pos.le⟩

end Order27
