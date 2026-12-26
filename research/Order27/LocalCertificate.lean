import Order27.LocalForms
import Order27.Congruence

/-! # Congruence certificates for a residue character -/
namespace Order27.Local.Character
open Matrix
variable (C : Character)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B : Mat ι} {D : Mat κ} {s t : Fin 4}

/-- A certificate consists of a rational congruence onto a positive
diagonal form and the sum of its one-dimensional marks. -/
def Certificate (A : Mat ι) (s : Fin 4) : Prop :=
  ∃ (P : Mat ι) (d : ι → ℚ), (∀ i, 0 < d i) ∧
    P * A * Pᵀ = diagonal d ∧ (∑ i, C.mark (d i)) = s

variable {C}

theorem Certificate.zero {A : Mat ι} {s : Fin 4} (c : Certificate C A s)
    (fact : RationalGram A) : s = 0 := by
  obtain ⟨P,b,pb,eq,rfl⟩ := c
  obtain ⟨Y,rfl⟩ := fact
  apply C.diagonal_zero pb
  refine ⟨P*Y,?_⟩
  rw [← eq,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Certificate.reindex (c : Certificate C A s) (e : κ ≃ ι) :
    Certificate C (A.submatrix e e) s := by
  obtain ⟨P,d,pos,eq,rfl⟩ := c
  refine ⟨P.submatrix e e,d ∘ e,fun i => pos (e i),?_,?_⟩
  · rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,eq,submatrix_diagonal_equiv]
  · exact e.sum_comp (fun i => C.mark (d i))

theorem Certificate.congr (c : Certificate C B s) (P : Mat ι) (eq : P * A * Pᵀ = B) :
    Certificate C A s := by
  obtain ⟨T,d,pos,diag,sg⟩ := c
  refine ⟨T*P,d,pos,?_,sg⟩
  rw [← eq] at diag
  rw [transpose_mul]
  simpa only [Matrix.mul_assoc] using diag

variable (C)

theorem Certificate.empty [IsEmpty ι] (A : Mat ι) : Certificate C A 0 := by
  refine ⟨1,fun _ => 1,fun _ => by norm_num,?_,by simp⟩
  ext i
  exact isEmptyElim i

theorem Certificate.scalar_mark {a : ℚ} (ha : 0 < a) : Certificate C (scalar a) (C.mark a) := by
  refine ⟨1,fun _ => a,fun _ => ha,?_,by simp⟩
  rw [Matrix.one_mul,transpose_one,Matrix.mul_one]
  ext ⟨⟩ ⟨⟩
  simp [scalar]

variable {C}

theorem Certificate.joined (c : Certificate C A s) (d : Certificate C D t) :
    Certificate C (join A D) (s+t) := by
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

theorem Certificate.bordered (c : Certificate C A s) (p : A.PosDef) (x : ι → ℚ)
    {a : ℚ} (pos : 0 < a - q A x x) :
    Certificate C (face A x a) (s + C.mark (a - q A x x)) := by
  obtain ⟨P,eq⟩ := Three.eliminate_last p x a
  exact (c.joined (Certificate.scalar_mark C pos)).congr P eq

end Order27.Local.Character
