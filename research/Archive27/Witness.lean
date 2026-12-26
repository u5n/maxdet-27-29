import Archive27.Matrix

/-!
# The surviving row

The off-diagonal value 3 occurs within classes of sizes 7, 7, 7, 6.
This matrix is exactly the Gram of a row rotation of the transpose of the
published witness.  Its determinant is recovered from the earlier signed
triangular multiplier and not inferred from the label in the archive.
-/

namespace Archive27

open Matrix
open Exact (Sq Signs gram)

def winner : Sq 27 := Matrix.of fun i j =>
  if i = j then 27 else if i.val / 7 = j.val / 7 then 3 else -1

def rotate : Equiv.Perm (Fin 27) where
  toFun := fun i => ⟨(i.val+6)%27,Nat.mod_lt _ (by decide)⟩
  invFun := fun i => ⟨(i.val+21)%27,Nat.mod_lt _ (by decide)⟩
  left_inv := by intro i;ext;simp;omega
  right_inv := by intro i;ext;simp;omega

def witness : Sq 27 :=
  (Exact.matrix 27 Exact.rows27)ᵀ.submatrix rotate (Equiv.refl _)

theorem witness_signs : Signs witness :=
  fun i j => Exact.isSign 27 Exact.rows27 j (rotate i)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem witness_gram : gram witness = winner := by
  have cert : each (fun i => each (fun j => decide
      (total (fun k => Exact.entry Exact.rows27 k ((i+6)%27) *
                       Exact.entry Exact.rows27 k ((j+6)%27)) 27 =
        if i = j then 27 else if i/7 = j/7 then 3 else -1)) 27) 27 = true := by
    decide +kernel
  simp only [each_iff,decide_eq_true_eq,total_fin] at cert
  ext i j
  simp only [gram,Matrix.mul_apply,winner,Matrix.of_apply,Fin.ext_iff]
  exact cert i j

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 30000 in
theorem witness_det : witness.det.natAbs = 13293406466724593664 := by
  have h : (Exact.matrix 27 Exact.rows27).det.natAbs = 13293406466724593664 := by
    apply Exact.check 27 Exact.left27
    decide +kernel
  rw [← h]
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_natAbs,Int.natCast_natAbs,witness,Matrix.abs_det_submatrix_equiv_equiv,
    Matrix.det_transpose]

theorem same_det {X Y : Sq 27} (h : gram X = gram Y) :
    X.det.natAbs = Y.det.natAbs := by
  have e := congrArg Matrix.det h
  rw [Exact.gram_det,Exact.gram_det,sq_eq_sq_iff_eq_or_eq_neg] at e
  rcases e with eq|eq <;> simp [eq]

theorem winner_det {X : Sq 27} (h : gram X = winner) :
    X.det.natAbs = 13293406466724593664 :=
  (same_det (h.trans witness_gram.symm)).trans witness_det

/-- A simultaneous reordering of rows and columns of a Gram matrix is
    induced by reordering rows of the sign matrix. -/
theorem permuted {X : Sq 27} (s : Signs X) (σ : Equiv.Perm (Fin 27)) :
    ∃ Y : Sq 27, Signs Y ∧ gram Y = (gram X).submatrix σ σ ∧
      Y.det.natAbs = X.det.natAbs := by
  refine ⟨X.submatrix σ (Equiv.refl _), fun i j => s (σ i) j, ?_, ?_⟩
  · ext i j
    rw [gram,gram,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  · apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_natAbs,Int.natCast_natAbs,Matrix.abs_det_submatrix_equiv_equiv]

#print axioms witness_gram
#print axioms witness_det

end Archive27
