import Order27.Invariant

/-! # Composing local diagonalization certificates -/
namespace Order27.Three
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B : Mat ι} {D : Mat κ} {s t : Fin 4}

theorem Certificate.reindex (c : Certificate A s) (e : κ ≃ ι) :
    Certificate (A.submatrix e e) s := by
  obtain ⟨P,d,pos,eq,rfl⟩ := c
  refine ⟨P.submatrix e e,d ∘ e,fun i => pos (e i),?_,?_⟩
  · rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,eq,submatrix_diagonal_equiv]
  · exact e.sum_comp (fun i => mark (d i))

theorem Certificate.congr (c : Certificate B s) (P : Mat ι) (eq : P * A * Pᵀ = B) :
    Certificate A s := by
  obtain ⟨T,d,pos,diag,sg⟩ := c
  refine ⟨T*P,d,pos,?_,sg⟩
  rw [← eq] at diag
  rw [transpose_mul]
  simpa only [Matrix.mul_assoc] using diag

theorem Certificate.empty [IsEmpty ι] (A : Mat ι) : Certificate A 0 := by
  refine ⟨1,fun _ => 1,fun _ => by norm_num,?_,by simp⟩
  ext i
  exact isEmptyElim i

theorem Certificate.scalar_mark {a : ℚ} (ha : 0 < a) : Certificate (scalar a) (mark a) := by
  refine ⟨1,fun _ => a,fun _ => ha,?_,by simp⟩
  rw [Matrix.one_mul,transpose_one,Matrix.mul_one]
  ext ⟨⟩ ⟨⟩
  simp [scalar]

theorem Certificate.joined (c : Certificate A s) (d : Certificate D t) :
    Certificate (join A D) (s+t) := by
  obtain ⟨P,a,pa,ea,rfl⟩ := c
  obtain ⟨Q,b,pb,eb,rfl⟩ := d
  refine ⟨join P Q,Sum.elim a b,?_,?_,?_⟩
  · rintro (i|j)
    · exact pa i
    · exact pb j
  · simp only [join,fromBlocks_transpose,transpose_zero,fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,ea,eb,fromBlocks_diagonal]
  · rw [Fintype.sum_sum_type]
    rfl

theorem eliminate_last (p : A.PosDef) (x : ι → ℚ) (a : ℚ) :
    ∃ P : Mat (ι ⊕ Unit),
      P * face A x a * Pᵀ = join A (scalar (a - q A x x)) := by
  let X := replicateCol Unit x
  let P : Mat (ι ⊕ Unit) := fromBlocks 1 0 (-(Xᵀ * A⁻¹)) 1
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr p.det_pos.ne'
  have sym : (A⁻¹)ᵀ = A⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial,p.inv.isHermitian.eq]
  have l : P * face A x a = fromBlocks A X 0 (scalar (a - q A x x)) := by
    change P * fromBlocks A X Xᵀ (scalar a) = _
    rw [← face_schur]
    change P * fromBlocks A X Xᵀ (scalar a) = fromBlocks A X 0 (scalar a - Xᵀ*A⁻¹*X)
    simp only [P,fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.neg_mul,
      Matrix.mul_assoc,nonsing_inv_mul _ unit,Matrix.mul_one,neg_add_cancel]
    rw [add_comm (-(Xᵀ * (A⁻¹ * X))), ← sub_eq_add_neg]
  refine ⟨P,?_⟩
  rw [l]
  simp only [P,join,fromBlocks_transpose,transpose_zero,transpose_one,transpose_neg,transpose_mul,
    transpose_transpose,sym,fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_neg,← Matrix.mul_assoc,mul_nonsing_inv _ unit,Matrix.one_mul,neg_add_cancel,
    add_zero,neg_zero,zero_add]

theorem Certificate.bordered (c : Certificate A s) (p : A.PosDef) (x : ι → ℚ)
    {a : ℚ} (pos : 0 < a - q A x x) :
    Certificate (face A x a) (s + mark (a - q A x x)) := by
  obtain ⟨P,eq⟩ := eliminate_last p x a
  exact (c.joined (Certificate.scalar_mark pos)).congr P eq

omit [DecidableEq ι] in
/-- Adjoining the all-ones column to a factorization of D - J
produces the extra one-dimensional pivot in the local invariant. -/
theorem augment (p : RationalGram (A - ones ι)) : RationalGram (face A 1 1) := by
  obtain ⟨X,eq⟩ := p
  let v := replicateCol Unit (1 : ι → ℚ)
  have vv : v * vᵀ = ones ι := by ext i j; simp [v,Matrix.mul_apply]
  have sc : scalar 1 = 1 := by ext ⟨⟩ ⟨⟩; simp [scalar]
  refine ⟨fromBlocks X v 0 (1 : Mat Unit),?_⟩
  simp only [face,sc,fromBlocks_transpose,transpose_zero,transpose_one,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,zero_add,vv,← eq,
    sub_add_cancel]
  rfl

end Order27.Three
