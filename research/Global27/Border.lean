import Exact.Search
import Global27.Code

/-!
# Integral bordering identities

The first three one-corner identities adapt Upper29/Border to a different
diagonal. We then update every cofactor and both diagonals of the final
two-point join. Unscaled identities over the integers suffice.
-/
namespace Global27
open Exact Matrix
open scoped Matrix

abbrev Pad (r : ℕ) := Fin r ⊕ Unit
abbrev Large (r : ℕ) := Matrix (Pad r) (Pad r) ℤ
abbrev IVec (r : ℕ) := Fin r → ℤ

variable {r : ℕ} {A : Sq r} {x : IVec r}
abbrev last : Pad r := Sum.inr ()

def border (A : Sq r) (x : IVec r) : Large r :=
  fromBlocks A (Matrix.of fun i _ => x i) (Matrix.of fun _ j => x j)
    (Matrix.of fun _ _ => 27)

@[simp] theorem left (i j : Fin r) : border A x (.inl i) (.inl j) = A i j := rfl
@[simp] theorem right (i : Fin r) : border A x (.inl i) last = x i := rfl
@[simp] theorem bottom (i : Fin r) : border A x last (.inl i) = x i := rfl
@[simp] theorem corner : (border A x) last last = 27 := rfl

theorem last_cofactor (B : Large r) :
    B.adjugate last last = (B.submatrix Sum.inl Sum.inl).det := by
  have eq : B.updateRow last (Pi.single last 1) =
      fromBlocks (B.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inr)
        0 (1 : Matrix Unit Unit ℤ) := by
    ext (i|⟨⟩) (j|⟨⟩) <;>
      simp [updateRow_apply, last]
  rw [adjugate_apply,eq,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem corner_cofactor (A : Sq r) (x : IVec r) :
    (border A x).adjugate last last = A.det :=
  last_cofactor _

theorem corner_system (A : Sq r) (x : IVec r) (j : Pad r) (i : Fin r) :
    (A *ᵥ fun k => (border A x).adjugate (.inl k) j) i +
      x i * (border A x).adjugate last j =
        (if Sum.inl i = j then (border A x).det else 0) := by
  have h := congrArg (fun M : Large r => M (.inl i) j) (mul_adjugate (border A x))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_one,mul_zero] at h
  exact h

def lastVec (A : Sq r) (x : IVec r) : IVec r :=
  fun k => (border A x).adjugate (.inl k) last

theorem last_system (A : Sq r) (x : IVec r) :
    A *ᵥ lastVec A x = (-A.det) • x := by
  ext i
  have h := corner_system A x last i
  rw [corner_cofactor, ite_eq_right (by simp [last])] at h
  rw [Pi.smul_apply,smul_eq_mul,neg_mul,mul_comm]
  exact eq_neg_of_add_eq_zero_left h

theorem last_eval (A : Sq r) (x : IVec r) :
    (border A x).det = x ⬝ᵥ lastVec A x + 27*A.det := by
  have h := congrArg (fun M : Large r => M last last) (mul_adjugate (border A x))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at h
  rw [← corner_cofactor A x]
  exact h.symm

theorem border_sym (sy : Aᵀ = A) (x : IVec r) : (border A x)ᵀ = border A x := by
  ext (i|⟨⟩) (j|⟨⟩)
  · exact congrArg (fun M : Sq r => M i j) sy
  all_goals rfl

theorem adj_sym (sy : Aᵀ = A) : A.adjugateᵀ = A.adjugate := by
  rw [Matrix.adjugate_transpose,sy]

theorem eval_last (nz : A.det ≠ 0) (x : IVec r) :
    lastVec A x = -(A.adjugate *ᵥ x) := by
  apply mulVec_injective_of_det_ne_zero nz
  rw [last_system,mulVec_neg,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,neg_smul]

theorem eval_border (nz : A.det ≠ 0) (x : IVec r) :
    (border A x).det = 27*A.det - x ⬝ᵥ (A.adjugate *ᵥ x) := by
  rw [last_eval,eval_last nz,dotProduct_neg]
  ring

theorem update_cofactor (nz : A.det ≠ 0) (sy : Aᵀ = A)
    (x : IVec r) (i j : Fin r) :
    A.det * (border A x).adjugate (.inl i) (.inl j) =
      (border A x).det * A.adjugate i j +
      (A.adjugate *ᵥ x) i * (A.adjugate *ᵥ x) j := by
  let B := border A x
  let y : IVec r := fun k => B.adjugate (.inl k) (.inl j)
  let z : IVec r := fun k => if k = j then B.det else 0
  have eq : (B.adjugate)ᵀ = B.adjugate := by
    rw [Matrix.adjugate_transpose,show Bᵀ = B from border_sym sy x]
  have e : B.adjugate last (.inl j) = -(A.adjugate *ᵥ x) j := by
    change B.adjugateᵀ (.inl j) last = _
    rw [eq]
    exact congrFun (eval_last nz x) j
  have system : A *ᵥ y + B.adjugate last (.inl j) • x = z := by
    ext k
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm (B.adjugate _ _),
      B,y,z,Sum.inl.injEq] using corner_system A x (.inl j) k
  have p := congrArg (fun w => (A.adjugate *ᵥ w) i) system
  rw [mulVec_add,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,e] at p
  have zz : (A.adjugate *ᵥ z) i = A.adjugate i j * B.det := by
    simp [mulVec,dotProduct,z]
  rw [zz] at p
  change A.det * y i = B.det * A.adjugate i j + _
  linarith only [p]

theorem update_diag (nz : A.det ≠ 0) (sy : Aᵀ = A)
    (x : IVec r) (i : Fin r) :
    A.det * (border A x).adjugate (.inl i) (.inl i) =
      A.adjugate i i * (border A x).det + (A.adjugate *ᵥ x) i ^ 2 := by
  rw [update_cofactor nz sy, sq, mul_comm (border A x).det]


def borderedValue {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (v : ι → ℤ) :=
  27*A.det - v ⬝ᵥ (A.adjugate *ᵥ v)

def join (v : IVec r) (z : ℤ) : Pad r → ℤ := Sum.elim v (fun _ => z)

theorem update_form (nz : A.det ≠ 0) (sy : Aᵀ = A)
    (x y : IVec r) (z : ℤ) :
    A.det * borderedValue (border A x) (join y z) =
    (border A x).det * borderedValue A y -
      (A.det * z - (A.adjugate *ᵥ x) ⬝ᵥ y)^2 := by
  let B := border A x
  let u := A.adjugate *ᵥ x
  let v := join y z
  have sym : B.adjugateᵀ = B.adjugate := by
    rw [Matrix.adjugate_transpose,show Bᵀ = B from border_sym sy x]
  have row (i : Fin r) : B.adjugate (.inl i) last = -u i := congrFun (eval_last nz x) i
  have col (i : Fin r) : B.adjugate last (.inl i) = -u i := by
    change B.adjugateᵀ (.inl i) last = _
    rw [sym,row]
  have leftSum (i : Fin r) :
      A.det * (B.adjugate *ᵥ v) (.inl i) =
        B.det * (A.adjugate *ᵥ y) i + u i * (u ⬝ᵥ y - A.det * z) := by
    change A.det * (∑ j : Pad r, B.adjugate (.inl i) j * v j) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique]
    change A.det * ((∑ j : Fin r, B.adjugate (.inl i) (.inl j)*y j) +
      B.adjugate (.inl i) last * z) = _
    rw [row,mul_add,Finset.mul_sum, mul_sub]
    have transform (j : Fin r) :
        A.det * (B.adjugate (.inl i) (.inl j)*y j) =
        B.det * (A.adjugate i j * y j) + u i * (u j * y j) := by
      rw [←mul_assoc,update_cofactor nz sy]
      unfold u B
      ring
    simp only [transform,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [mulVec,dotProduct]
    ring
  have lastSum : (B.adjugate *ᵥ v) last = A.det*z - u ⬝ᵥ y := by
    change (∑ j : Pad r, B.adjugate last j * v j) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique]
    change (∑ j : Fin r, B.adjugate last (.inl j)*y j) + B.adjugate last last*z = _
    rw [show B.adjugate last last = A.det from corner_cofactor _ _]
    simp only [col,neg_mul,Finset.sum_neg_distrib,dotProduct]
    ring
  have mixed : A.det * (v ⬝ᵥ (B.adjugate *ᵥ v)) =
      B.det * (y ⬝ᵥ (A.adjugate *ᵥ y)) + (A.det*z - u ⬝ᵥ y)^2 := by
    change A.det * (∑ i : Pad r, v i * (B.adjugate *ᵥ v) i) = _
    simp only [Fintype.sum_sum_type,Fintype.sum_unique]
    change A.det * ((∑ i : Fin r, y i * (B.adjugate *ᵥ v) (.inl i)) +
      z * (B.adjugate *ᵥ v) last) = _
    rw [lastSum,mul_add,Finset.mul_sum]
    have transform (i : Fin r) :
        A.det * (y i * (B.adjugate *ᵥ v) (.inl i)) =
        B.det * (y i * (A.adjugate *ᵥ y) i) + (u i * y i) * (u ⬝ᵥ y - A.det*z) := by
      rw [mul_left_comm, leftSum]
      ring
    simp only [transform,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,dotProduct]
    ring
  change A.det * (27*B.det - v ⬝ᵥ (B.adjugate *ᵥ v)) =
    B.det * (27*A.det - y ⬝ᵥ (A.adjugate *ᵥ y)) - (A.det*z-u ⬝ᵥ y)^2
  rw [mul_sub,mixed]
  ring

end Global27
