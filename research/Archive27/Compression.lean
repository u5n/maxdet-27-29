import Archive27.Opposite

/-!
# An invariant three-dimensional integer action

After row and column permutations both Gram matrices are the model.
The action on the three contrast coordinates is prescribed up to transpose.
It works from both sides, including on the embedded contrast subspace.
-/

namespace Archive27.Contrast

open Matrix
open Exact (Sq Signs gram)

/-- For o=true this is the circulant with first row (7,-1,1).
    The other orientation gives its transpose. -/
def T (o : Bool) : Sq 3 := Matrix.of fun i j => recipe o j.castSucc i

private def rightInverse (o : Bool) : Sq 3 :=
  Matrix.of fun i j => 7 * T o i j + 1

theorem T_transpose (o : Bool) : (T o)ᵀ = T (!o) := by
  have e : ∀ b : Bool, ∀ p : Fin 3 × Fin 3, T b p.2 p.1 = T (!b) p.1 p.2 :=
    by decide +kernel
  exact Matrix.ext (fun i j => e o (i,j))

private theorem T_inverse (o : Bool) :
    (T o)ᵀ * rightInverse o = (364:ℤ) • (1 : Sq 3) := by
  have e : ∀ b : Bool, ∀ p : Fin 3 × Fin 3,
      ((T b)ᵀ * rightInverse b) p.1 p.2 = ((364:ℤ) • (1 : Sq 3)) p.1 p.2 :=
    by decide +kernel
  exact Matrix.ext (fun i j => e o (i,j))

theorem T_metric (o : Bool) : T o * (T o)ᵀ =
    Matrix.of (fun i j => if i = j then (51:ℤ) else -1) := by
  have e : ∀ b : Bool, ∀ p : Fin 3 × Fin 3,
      (T b * (T b)ᵀ) p.1 p.2 = if p.1 = p.2 then 51 else -1 := by decide +kernel
  exact Matrix.ext (fun i j => e o (i,j))

theorem T_frame : ∀ o : Bool, ∀ j : Fin 27, ∀ i : Fin 3,
    (T o * F) i j = recipe o (slot j) i := by decide +kernel

set_option maxHeartbeats 50000000 in
private theorem eigenframe (o : Bool) :
    winner * Fᵀ = Fᵀ * (T o * (T o)ᵀ) := by
  rw [T_metric]
  have e : ∀ p : Fin 27 × Fin 3, (winner * Fᵀ) p.1 p.2 =
      (Fᵀ * (Matrix.of (fun i j => if i = j then (51:ℤ) else -1) : Sq 3)) p.1 p.2 :=
    by decide +kernel
  exact Matrix.ext (fun i j => e (i,j))

/-- Direct cancellation using an integer multiplier, without passing
    from the lattice to a field. -/
theorem invariant {X : Sq 27} {o : Bool} (hg : gram X = winner) (e : F * X = T o * F) :
    X * Fᵀ = Fᵀ * T o := by
  have eq : X * Fᵀ * (T o)ᵀ = Fᵀ * T o * (T o)ᵀ := by
    calc
      _ = X * (F * X)ᵀ := by rw [e,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = gram X * Fᵀ := by rw [Matrix.transpose_mul,gram,Matrix.mul_assoc]
      _ = _ := by rw [hg,eigenframe o,Matrix.mul_assoc]
  have t := congrArg (fun V : Matrix (Fin 27) (Fin 3) ℤ => V * rightInverse o) eq
  simp only [Matrix.mul_assoc,T_inverse,Matrix.mul_smul,Matrix.mul_one] at t
  ext i j
  exact mul_left_cancel₀ (show (364:ℤ) ≠ 0 by decide)
    (congrArg (fun V : Matrix (Fin 27) (Fin 3) ℤ => V i j) t)

structure Model (Y : Sq 27) (o : Bool) : Prop where
  signs : Signs Y
  rows : gram Y = winner
  cols : gram Yᵀ = winner
  quotient : F * Y = T o * F
  subspace : Y * Fᵀ = Fᵀ * T o

theorem Model.transpose {Y : Sq 27} {o : Bool} (p : Model Y o) : Model Yᵀ (!o) := by
  refine ⟨Exact.trans_sign p.signs,p.cols,?_,?_,?_⟩
  · rw [Matrix.transpose_transpose,p.rows]
  · have q := congrArg Matrix.transpose p.subspace
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,T_transpose] using q
  · have q := congrArg Matrix.transpose p.quotient
    simpa only [Matrix.transpose_mul,T_transpose] using q

theorem normal_form {X : Sq 27} (s : Signs X) (h : ∀ j, ∏ i, X i j = 1)
    (left : Standard (gram X)) :
    ∃ (u v : Equiv.Perm (Fin 27)) (o : Bool), Model (X.submatrix u v) o := by
  obtain ⟨σ,hg⟩ := left
  let Z := X.submatrix σ.symm id
  have t : Signs Z := fun i j => s (σ.symm i) j
  have m (j : Fin 27) : ∏ i, Z i j = 1 :=
    (Equiv.prod_comp σ.symm (fun i => X i j)).trans (h j)
  have a : gram Z = winner := by
    have e : gram Z = (gram X).submatrix σ.symm σ.symm := by
      ext i j
      rw [gram,gram,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
      rfl
    rw [e,hg]
    ext i j
    simp
  obtain ⟨τ,o,H,w⟩ := oriented t m a
  let Y := X.submatrix σ.symm τ.symm
  have r : gram Y = winner := by
    rw [← a]
    ext i j
    rw [Exact.gram_entry,Exact.gram_entry]
    exact Equiv.sum_comp τ.symm (fun k => Z i k * Z j k)
  have c : gram Yᵀ = winner := by
    have e : gram Yᵀ = (gram Zᵀ).submatrix τ.symm τ.symm := by
      ext i j
      rw [gram,gram,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
      rfl
    rw [e,H]
    ext i j
    simp
  have q : F * Y = T o * F := by
    ext i j
    change signature Z (τ.symm j) i = _
    rw [w,τ.apply_symm_apply,T_frame]
  exact ⟨σ.symm,τ.symm,o,fun i j => s _ _,r,c,q,invariant r q⟩

#print axioms normal_form

end Archive27.Contrast
