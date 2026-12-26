import Exact.Search

/-!
# An integral certificate for a one-row Schur energy

All identities are over ℤ. The signed entries in a new row x give a
sum of squares after applying integral elimination rows L.  Separate
dual rows selectively test the maximum-deletion condition.
-/
namespace Upper29
open Matrix Exact
open scoped Matrix

abbrev Pad (r : ℕ) := Fin r ⊕ Unit
abbrev Large (r : ℕ) := Matrix (Pad r) (Pad r) ℤ
abbrev Vec (r : ℕ) := Fin r → ℤ

variable {r : ℕ} {A L : Sq r} {x : Vec r}
abbrev last : Pad r := Sum.inr ()

def border (A : Sq r) (x : Vec r) : Large r :=
  fromBlocks A (Matrix.of fun i _ => x i) (Matrix.of fun _ j => x j)
    (Matrix.of fun _ _ => 29)

@[simp] theorem left (i j : Fin r) : border A x (.inl i) (.inl j) = A i j := rfl
@[simp] theorem right (i : Fin r) : border A x (.inl i) last = x i := rfl
@[simp] theorem bottom (i : Fin r) : border A x last (.inl i) = x i := rfl
@[simp] theorem corner : (border A x) last last = 29 := rfl

theorem last_cofactor (B : Large r) :
    B.adjugate last last = (B.submatrix Sum.inl Sum.inl).det := by
  have eq : B.updateRow last (Pi.single last 1) =
      fromBlocks (B.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inr)
        0 (1 : Matrix Unit Unit ℤ) := by
    ext (i|⟨⟩) (j|⟨⟩) <;>
      simp [updateRow_apply, last]
  rw [adjugate_apply,eq,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem corner_cofactor (A : Sq r) (x : Vec r) :
    (border A x).adjugate last last = A.det :=
  last_cofactor _

theorem corner_system (A : Sq r) (x : Vec r) (j : Pad r) (i : Fin r) :
    (A *ᵥ fun k => (border A x).adjugate (.inl k) j) i +
      x i * (border A x).adjugate last j =
        (if Sum.inl i = j then (border A x).det else 0) := by
  have h := congrArg (fun M : Large r => M (.inl i) j) (mul_adjugate (border A x))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_one,mul_zero] at h
  exact h

def lastVec (A : Sq r) (x : Vec r) : Vec r :=
  fun k => (border A x).adjugate (.inl k) last

theorem last_system (A : Sq r) (x : Vec r) :
    A *ᵥ lastVec A x = (-A.det) • x := by
  ext i
  have h := corner_system A x last i
  rw [corner_cofactor, ite_eq_right (by simp [last])] at h
  rw [Pi.smul_apply,smul_eq_mul,neg_mul,mul_comm]
  exact eq_neg_of_add_eq_zero_left h

theorem last_eval (A : Sq r) (x : Vec r) :
    (border A x).det = x ⬝ᵥ lastVec A x + 29*A.det := by
  have h := congrArg (fun M : Large r => M last last) (mul_adjugate (border A x))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one] at h
  rw [← corner_cofactor A x]
  exact h.symm

def energy (L : Sq r) (c x : Vec r) := ∑ i, c i * ((L *ᵥ x) i)^2

theorem diagonalise (sy : Aᵀ = A) (lo : L.IsLowerTriangular)
    (up : (L*A).IsUpperTriangular) (c : Vec r) (W : ℤ)
    (diag : ∀ i, (L*A) i i * L i i * c i = W) :
    L * A * Lᵀ * diagonal c = W • (1 : Sq r) := by
  have lower (i j : Fin r) (h : j < i) : (L * A * Lᵀ) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with a|a
    · rw [up a,zero_mul]
    rw [Matrix.transpose_apply,lo (h.trans_le a),mul_zero]
  have sym : (L*A*Lᵀ)ᵀ = L*A*Lᵀ := by
    rw [transpose_mul,transpose_transpose,transpose_mul,sy,Matrix.mul_assoc]
  ext i j
  rw [mul_diagonal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [← sym,Matrix.transpose_apply,lower j i h,ite_eq_right h.ne,zero_mul,mul_zero]
  · rw [ite_eq_left rfl,mul_one,Matrix.mul_apply,Finset.sum_eq_single i]
    · exact diag i
    · intro k _ ne
      rcases ne.lt_or_gt with a|a
      · rw [up a,zero_mul]
      rw [Matrix.transpose_apply,lo a,mul_zero]
    · simp
  rw [lower i j h,ite_eq_right h.ne',zero_mul,mul_zero]

theorem schur (x : Vec r) (nA : A.det ≠ 0) (nL : L.det ≠ 0)
    (c : Vec r) (W : ℤ) (h : L * A * Lᵀ * diagonal c = W • (1 : Sq r)) :
    W * (border A x).det = A.det * (29*W - energy L c x) := by
  let y := Lᵀ *ᵥ (diagonal c *ᵥ (L *ᵥ x))
  have dual : (L*A) *ᵥ y = W • (L *ᵥ x) := by
    unfold y
    rw [mulVec_mulVec,mulVec_mulVec,h,smul_mulVec,one_mulVec]
  have row : W • lastVec A x = (-A.det) • y := by
    apply mulVec_injective_of_det_ne_zero (M:=L*A) (by rw [det_mul]; exact mul_ne_zero nL nA)
    rw [mulVec_smul,mulVec_smul,dual, ← mulVec_mulVec,last_system,mulVec_smul,smul_comm]
  have sum : x ⬝ᵥ y = energy L c x := by
    unfold y energy
    rw [dotProduct_mulVec,vecMul_transpose]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (L *ᵥ x) i * ((diagonal c *ᵥ (L *ᵥ x)) i) = _
    simp [mulVec,dotProduct,diagonal_apply]
    ring
  have eq : W * (x ⬝ᵥ lastVec A x) = (-A.det) * energy L c x := by
    rw [← sum, ← smul_eq_mul, ← dotProduct_smul, row,dotProduct_smul,smul_eq_mul]
  rw [last_eval,mul_add,eq]
  ring

theorem dual_identity (A : Sq r) (x v : Vec r) (i : Fin r) (q : ℤ)
    (check : v ᵥ* A = Pi.single i q) (j : Pad r) (only : j = Sum.inl i ∨ j = last) :
    q * (border A x).adjugate (.inl i) j +
      (v ⬝ᵥ x) * (border A x).adjugate last j =
        (if Sum.inl i = j then v i * (border A x).det else 0) := by
  let z : Vec r := fun k => (border A x).adjugate (.inl k) j
  have h : (v ᵥ* A) ⬝ᵥ z = q * (border A x).adjugate (.inl i) j := by
    rw [check]
    simp [dotProduct,Pi.single_apply,z]
  rw [← h, ← dotProduct_mulVec]
  unfold dotProduct
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  calc
    _ = ∑ k, v k * (if Sum.inl k = j then (border A x).det else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc,← mul_add]
      exact congrArg (v k * ·) (corner_system A x j k)
    _ = _ := by
      rcases only with rfl|rfl <;> simp [last]

theorem deletion (sy : Aᵀ = A) (x v : Vec r) (i : Fin r) (q : ℤ)
    (check : v ᵥ* A = Pi.single i q) :
    q^2 * (border A x).adjugate (.inl i) (.inl i) =
    q * v i * (border A x).det + (v ⬝ᵥ x)^2 * A.det := by
  have sym : (border A x)ᵀ = border A x := by
    ext (i|⟨⟩) (j|⟨⟩)
    · exact congrArg (fun M : Sq r => M i j) sy
    all_goals rfl
  have co := Matrix.adjugate_transpose (border A x)
  rw [sym] at co
  have swap : (border A x).adjugate last (.inl i) =
      (border A x).adjugate (.inl i) last :=
    congrArg (fun M : Large r => M (.inl i) last) co
  have a := dual_identity A x v i q check (.inl i) (.inl rfl)
  rw [swap,ite_eq_left rfl] at a
  have b := dual_identity A x v i q check last (.inr rfl)
  rw [corner_cofactor,ite_eq_right (by simp [last])] at b
  linear_combination q*a - (v ⬝ᵥ x)*b

theorem test_deletion (sy : Aᵀ = A) (x v : Vec r) (i : Fin r) (q : ℤ)
    (check : v ᵥ* A = Pi.single i q) (p : 0 < A.det)
    (mx : (border A x).adjugate (.inl i) (.inl i) ≤ A.det)
    {W E : ℤ} (pw : 0 < W) (eq : W * (border A x).det = A.det * E) :
    q * v i * E + W * (v ⬝ᵥ x)^2 ≤ W * q^2 := by
  apply le_of_mul_le_mul_right _ p
  calc
    _ = W*(q*v i*(border A x).det + (v ⬝ᵥ x)^2 * A.det) := by
      linear_combination - (q*v i) * eq
    _ = W * q^2 * (border A x).adjugate (.inl i) (.inl i) := by rw [← deletion sy x v i q check, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left mx (mul_nonneg pw.le (sq_nonneg q))

end Upper29
