import Exact.Basics
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Integral complementary minors in codimension two

Let Y be any integral matrix with two more columns than rows. For an
integral solution Z of (YYᵀ) Z = L Y, form B = L I − Yᵀ Z. Every principal
minor of order two of B, multiplied by det(YYᵀ), is an integer square.
The proof borders Y by two coordinate vectors. No invertibility of Y or
of its Gram matrix is used in the determinant identity.
-/

namespace Global29.Complement
open Matrix

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq κ]
    {Y Z : Matrix ρ κ ℤ} {L : ℤ}

def residual (Y Z : Matrix ρ κ ℤ) (L : ℤ) :=
  L • (1 : Matrix κ κ ℤ) - Yᵀ * Z

theorem orthogonal (h : (Y*Yᵀ)*Z = L • Y) : Y * residual Y Z L = 0 := by
  rw [residual, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_self]

theorem norm (h : (Y*Yᵀ)*Z = L • Y) :
    (residual Y Z L)ᵀ * residual Y Z L = L • residual Y Z L := by
  conv_lhs => lhs; unfold residual
  rw [transpose_sub,transpose_smul,transpose_one,transpose_mul,transpose_transpose,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,orthogonal h,Matrix.mul_zero,sub_zero]

theorem nonneg (h : (Y*Yᵀ)*Z = L • Y) (pos : 0 < L) (i : κ) :
    0 ≤ residual Y Z L i i := by
  apply nonneg_of_mul_nonneg_right _ pos
  change 0 ≤ (L • residual Y Z L) i i
  rw [← norm h,Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem symmetric (h : (Y*Yᵀ)*Z = L • Y) (pos : 0 < L) (i j : κ) :
    residual Y Z L i j = residual Y Z L j i := by
  apply mul_left_cancel₀ pos.ne'
  change (L • residual Y Z L) i j = (L • residual Y Z L) j i
  rw [← norm h]
  simp only [Matrix.mul_apply,transpose_apply,mul_comm]

/-- The appended rows have their unique nonzero coordinate in positions q 0 and q 1. -/
private def enlarged (Y : Matrix ρ κ ℤ) (q : Fin 2 → κ) : Matrix (ρ ⊕ Fin 2) κ ℤ :=
  Matrix.of (Sum.elim (fun a => Y a) (fun b i => if i = q b then 1 else 0))

omit [Fintype ρ] in
private theorem gram_blocks (Y : Matrix ρ κ ℤ) (q : Fin 2 → κ) :
    enlarged Y q * (enlarged Y q)ᵀ =
    fromBlocks (Y * Yᵀ) (Y.submatrix id q) (Yᵀ.submatrix q id)
      ((1 : Matrix κ κ ℤ).submatrix q q) := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply,enlarged,Function.swap,Matrix.one_apply,eq_comm]

variable [DecidableEq ρ]

private theorem annihilate (h : (Y*Yᵀ)*Z = L • Y) (q : Fin 2 → κ) :
    (enlarged Y q * (enlarged Y q)ᵀ) *
      (fromBlocks (1 : Matrix ρ ρ ℤ) (-(Z.submatrix id q)) 0 (L • (1 : Matrix (Fin 2) (Fin 2) ℤ))) =
    fromBlocks (Y*Yᵀ) 0 (Yᵀ.submatrix q id) ((residual Y Z L).submatrix q q) := by
  have top : (Y*Yᵀ) * Z.submatrix id q = L • Y.submatrix id q := by
    ext i j
    exact congrArg (fun M : Matrix ρ κ ℤ => M i (q j)) h
  rw [gram_blocks,fromBlocks_multiply,Matrix.mul_one,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_zero,
    add_zero,add_zero,Matrix.mul_neg,top,Matrix.mul_smul,Matrix.mul_one,neg_add_cancel,
    Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_one]
  congr 1
  ext i j
  simp only [residual,Matrix.submatrix_apply,Matrix.neg_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,id_eq,sub_eq_add_neg,add_comm]

theorem minor_square (h : (Y*Yᵀ)*Z = L • Y)
    (size : Fintype.card ρ + 2 = Fintype.card κ) (i j : κ) :
    ∃ u : ℤ, u^2 = (Y*Yᵀ).det *
      (residual Y Z L i i * residual Y Z L j j -
       residual Y Z L i j * residual Y Z L j i) := by
  let q : Fin 2 → κ := fun a => if a=0 then i else j
  let e : (ρ ⊕ Fin 2) ≃ κ := Fintype.equivOfCardEq (by simpa)
  let W := (enlarged Y q).submatrix id e
  have g : W * Wᵀ = enlarged Y q * (enlarged Y q)ᵀ :=
    submatrix_mul_transpose_submatrix e (enlarged Y q)
  refine ⟨W.det * L,?_⟩
  have b := congrArg Matrix.det (annihilate h q)
  rw [← g,det_mul,det_mul,det_transpose,det_fromBlocks_zero₂₁,det_one,one_mul,det_smul,
    det_one,mul_one,Fintype.card_fin,det_fromBlocks_zero₁₂,det_fin_two] at b
  rw [mul_pow,sq]
  exact b

theorem square_class {p m u v : ℤ} (pm : Prime p) (nz : m ≠ 0)
    (h : u^2 = (p*m^2)*v) : ∃ a : ℤ, v = p*a^2 := by
  obtain ⟨b,hb⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=2) (by decide)).mp
    (show m^2 ∣ u^2 from ⟨p*v,by rw [h];ring⟩)
  have h' : b^2 = p*v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [← mul_pow,← hb,h]
    ring
  obtain ⟨a,ha⟩ := pm.dvd_of_dvd_pow (show p ∣ b^2 from ⟨_,h'⟩)
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ pm.ne_zero
  rw [← h',ha]
  ring

theorem area {p m : ℤ} (h : (Y*Yᵀ)*Z = L • Y)
    (size : Fintype.card ρ + 2 = Fintype.card κ) (pos : 0 < L)
    (det : (Y*Yᵀ).det = p*m^2) (pm : Prime p) (nz : m ≠ 0) (i j : κ) :
    ∃ a : ℤ, residual Y Z L i i * residual Y Z L j j -
      (residual Y Z L i j)^2 = p*a^2 := by
  obtain ⟨u,b⟩ := minor_square h size i j
  rw [det,symmetric h pos j i,← sq] at b
  exact square_class pm nz b

#check area
#print axioms area
end Global29.Complement
