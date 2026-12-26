import Upper29.Core

/-!
# Verification of the numeric side conditions on a search page

The list of elimination rows proves both the parent determinant and
the exact energy identity. The per-page probes may be any subset of
valid dual rows. Omitting a probe can only enlarge the list to check.
-/
namespace Upper29
open Matrix Exact
variable {r : ℕ} {u : ℕ → ℤ} {g : Raw} {p : Page} {T : ℤ}

theorem every_iff {f : ℕ → Bool} : every r f = true ↔ ∀ i < r, f i = true := by
  simp [every]

theorem total_fin (u : ℕ → ℤ) (r : ℕ) : total u r = ∑ i : Fin r, u i.val := by
  induction r with
  | zero => simp [total]
  | succ r ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

theorem product_fin (u : ℕ → ℤ) (r : ℕ) :
    product u r = ∏ i : Fin r, u i.val := by
  induction r with
  | zero => simp [product]
  | succ r ih => rw [product,ih,Fin.prod_univ_castSucc]; rfl

theorem total_extend {i : ℕ} (small : i ≤ r) (bounded : ∀ j, i ≤ j → u j = 0) :
    total u i = total u r := by
  induction r, small using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [total,bounded n h,add_zero]; exact ih

theorem sparse_lemma (v : Sparse) (bounded : ∀ j, r ≤ j → u j = 0) :
    (∑ i : Fin r, u i.val * value v i.val) = applySparse u v := by
  induction v with
  | nil => simp [value,applySparse]
  | cons a l ih =>
    obtain ⟨k,t⟩ := a
    simp only [value,applySparse,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : k < r
    · let j : Fin r := ⟨k,h⟩
      have iff (i : Fin r) : i.val = k ↔ i = j := by exact ⟨fun e => Fin.ext e, fun h => congrArg Fin.val h⟩
      simp [iff,mul_ite,j,mul_comm]
    rw [bounded k (not_lt.mp h),mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right (by omega),mul_zero,mul_zero]

theorem Raw.rule (g : Raw) (j : Fin r) (bounded : ∀ k, r ≤ k → u k = 0) :
    ((fun i : Fin r => u i.val) ᵥ* (g.mat r)) j = g.cross u (total u r) j := by
  simp only [vecMul,dotProduct,Raw.mat,Matrix.of_apply,Raw.cell,Raw.cross,
    total_fin,mul_add,mul_one,Finset.sum_add_distrib,Fin.val_inj]
  rw [← sparse_lemma _ bounded, Finset.mul_sum]
  simp [mul_ite,mul_left_comm,mul_comm]

theorem Line.extend (a : Line) (i : Fin r) :
    ∀ j, r ≤ j → a.coeff i j = 0 := by
  intro j hj
  exact ite_eq_right (by omega)

theorem Line.total (a : Line) (i : Fin r) :
    Upper29.total (a.coeff i) (i+1) = Upper29.total (a.coeff i) r := by
  refine total_extend i.isLt ?_
  exact fun _ h => ite_eq_right (by omega)

theorem Probe.extend (a : Probe) (r : ℕ) :
    ∀ j, r ≤ j → a.coeff r j = 0 :=
  fun _ h => ite_eq_right (not_lt.mpr h)

theorem Probe.dual {a : Probe} (h : a.ok g r = true) :
    a.index < r ∧ a.sum = total (a.coeff r) r ∧
    ∀ i : Fin r, i.val = a.index →
      (fun j : Fin r => a.coeff r j) ᵥ* (g.mat r) = Pi.single i a.scale := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,every_iff] at h
  obtain ⟨⟨hi,hs⟩,hg⟩ := h
  refine ⟨hi,hs,?_⟩
  intro i eq
  ext j
  rw [g.rule j (a.extend r),← hs,hg j j.isLt,← eq]
  simp [Pi.single_apply,eq_comm, Fin.val_inj]

namespace Page

def L (p : Page) (r : ℕ) : Sq r :=
  Matrix.of fun i j => (p.row i).coeff i j

def cost (p : Page) (r : ℕ) : Vec r := fun i => (p.row i).cost

theorem lower (p : Page) (r : ℕ) : (p.L r).IsLowerTriangular := by
  intro i j h
  change i < j at h
  exact ite_eq_right (not_le.mpr h)

structure Valid (p : Page) (g : Raw) (r : ℕ) (T : ℤ) : Prop where
  size : r < 29
  positive : 0 < p.W
  floor_nonneg : 0 ≤ p.floor
  threshold : p.D * p.floor^(28-r+1) ≤ T * p.W^(28-r+1)
  rows : p.lines.length = r
  det : (g.mat r).det = p.D
  nz : (p.L r).det ≠ 0
  upper : (p.L r*g.mat r).IsUpperTriangular
  diag : ∀ i, (p.L r*g.mat r) i i * p.L r i i * p.cost r i = p.W
  costs : ∀ i : Fin r, 0 < p.cost r i
  main : ∀ i : Fin r, 0 < unpack (p.row i).bits i
  sums : ∀ i : Fin r, (p.row i).sum = total ((p.row i).coeff i) r
  twins : ∀ i : Fin r, (p.row i).twin = true → 0 < i.val ∧ g.col (i-1) = g.col i
  probes : ∀ q ∈ p.probes, q.ok g r = true

theorem verified (h : p.algebra g r T = true) : p.Valid g r T := by
  simp only [algebra,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,every_iff,List.all_eq_true,
    Line.ok,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨size,pw,f,b⟩,rows⟩,d⟩,check⟩,probes⟩ := h
  have row (i : Fin r) := check i i.isLt
  have costs (i : Fin r) : 0 < p.cost r i := (row i).1.1.1.1.1
  have pos (i : Fin r) : 0 < p.L r i i := (row i).1.1.1.1.2.1
  have sum (i : Fin r) : (p.row i).sum = total ((p.row i).coeff i) r :=
    (row i).1.1.1.2.trans (Line.total _ i)
  have cross (i j : Fin r) :
      (p.L r * g.mat r) i j = g.cross ((p.row i).coeff i) (p.row i).sum j := by
    rw [sum]
    exact g.rule j ((p.row i).extend i)
  have upper : (p.L r * g.mat r).IsUpperTriangular := by
    intro i j lt
    rw [cross]
    exact (row i).1.2 j lt
  have pivot (i : Fin r) : (p.L r * g.mat r) i i = (p.row i).pivot :=
    (cross i i).trans (row i).1.1.2
  have main (i : Fin r) : p.L r i i = unpack (p.row i).bits i := ite_eq_left le_rfl
  have nz : (p.L r).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ (p.lower r)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (pos i).ne'
  have det : (g.mat r).det = p.D := by
    apply mul_right_cancel₀ nz
    rw [mul_comm _ (p.L r).det,← det_mul, Matrix.det_of_isUpperTriangular upper,
      Matrix.det_of_isLowerTriangular _ (p.lower r)]
    simp only [pivot,main]
    simp only [determinant,beq_iff_eq,product_fin] at d
    exact d.symm
  refine ⟨size,pw,f,b,rows,det,nz,upper,?_,costs,?_,sum,?_,probes⟩
  · intro i
    rw [pivot]
    exact (row i).1.1.1.1.2.2
  · intro i
    rw [← main]
    exact pos i
  intro i hit
  exact (row i).2.resolve_left (by simp [hit])

theorem Valid.energy (h : p.Valid g r T) (sy : (g.mat r)ᵀ = g.mat r)
    (nz : (g.mat r).det ≠ 0) (x : Vec r) :
    p.W * (border (g.mat r) x).det =
      (g.mat r).det * (29*p.W - Upper29.energy (p.L r) (p.cost r) x) :=
  schur x nz h.nz _ _ (diagonalise sy (p.lower r) h.upper _ _ h.diag)

end Page
end Upper29
