import Order27.Stability
import Order27.SquareParts

/-! # Exact stability classification and a strict integer upper bound -/
namespace Order27
open Matrix Exact.Blocks
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {G : Mat ι} {A : Exact.Sq 27} {k : ℕ}

/-- The high end of the entire relaxation consists of just the canonical
(5,5,5,4,4,4) matrix and its simultaneous permutations. -/
theorem summit_classification (r : Relax 27 G) (size : Fintype.card ι = 27)
    (big : barrier ≤ G.det) :
    (∃ e : Fin summit.sum ≃ ι, G.submatrix e e = model 6 summit) ∧
      G.det = (4:ℚ)^26 * U := by
  obtain ⟨L,valid,total,perm,det⟩ := clustered_model (by decide : 0 < 6) r
    (stable r size big) (by omega)
  rw [size] at valid total det
  have large : 204700000000^2 ≤ value 6 L := by
    suffices (204700000000:ℚ)^2 ≤ (value 6 L : ℚ) by exact_mod_cast this
    norm_num [barrier] at big det
    linarith only [big,det]
  have eq := summit_only valid total large
  subst L
  refine ⟨perm,?_⟩
  have val : value 6 summit = 41939062234274385100800 := by decide +kernel
  rw [val] at det
  norm_num [U] at det ⊢
  linarith only [det]

theorem summit_not_square (k : ℕ) : (k:ℚ)^2 ≠ U := by
  intro eq
  have e : k^2 = 41939062234274385100800 := by unfold U at eq; exact_mod_cast eq
  have f := congrArg Nat.sqrt e
  rw [Nat.sqrt_eq'] at f
  rw [f] at e
  exact (by decide +kernel : Nat.sqrt 41939062234274385100800 ^ 2 ≠ 41939062234274385100800) e

theorem stable_bound (c : Exact.Candidate A (2^26*k)) : k ≤ 204699999999 := by
  by_contra! gt
  have big : barrier ≤ (liftQ A).det := by
    rw [barrier,candidate_det c]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt gt) _)
      (by positivity)
  have eq := (summit_classification (candidate_relax c) (Fintype.card_fin _) big).2
  rw [candidate_det c] at eq
  exact summit_not_square k (mul_left_cancel₀ (by positivity) eq)

/-- Unconditional strict improvement over the rounded Ehlich bound. -/
theorem upper_stability : Exact.Upper 27 (2^26*204699999999) :=
  upper_of_candidate stable_bound

/-- Rational Gram factorizability is enough for the local obstruction. -/
def RationalGram (G : Mat ι) := ∃ X : Mat ι, G = X * Xᵀ

omit [DecidableEq ι] [DecidableEq κ] in
theorem RationalGram.reindex (p : RationalGram G) (e : κ ≃ ι) :
    RationalGram (G.submatrix e e) := by
  obtain ⟨X,rfl⟩ := p
  refine ⟨X.submatrix e e,?_⟩
  rw [transpose_submatrix,submatrix_mul_equiv]

theorem candidate_factor {d : ℕ} (c : Exact.Candidate A d) : RationalGram (liftQ A) := by
  obtain ⟨X,h⟩ := c.integral
  refine ⟨liftQ X,?_⟩
  rw [h]
  ext i j
  simp only [Exact.gram,liftQ_apply,Matrix.mul_apply,transpose_apply,Int.cast_sum,Int.cast_mul]

/-- The complete seven-case reduction for clustered candidates above the record threshold. -/
theorem clustered_cases (c : Exact.Candidate A (2^26*k)) (hk : 198087192576 ≤ k)
    (cl : Clustered (liftQ A)) :
    ∃ L, L ∈ squareParts ∧ value 6 L = k^2 ∧ RationalGram (model 6 L) ∧
      ∃ e : Fin L.sum ≃ Fin 27, (liftQ A).submatrix e e = model 6 L := by
  obtain ⟨L,valid,total,⟨e,perm⟩,det⟩ := clustered_model (by decide : 0 < 6)
    (candidate_relax c) cl (by rw [Fintype.card_fin])
  rw [Fintype.card_fin] at valid total det
  rw [candidate_det c] at det
  have square : value 6 L = k^2 := by
    suffices (value 6 L : ℚ) = (k:ℚ)^2 by exact_mod_cast this
    norm_num at det
    linarith only [det]
  have fac := (candidate_factor c).reindex e
  rw [perm] at fac
  exact ⟨L,square_only valid total hk square,square,fac,e,perm⟩

end Order27
