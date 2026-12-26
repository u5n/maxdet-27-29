import Global29.RankCheck
import Global29.Orient
import Global29.Pins

/-!
# Lower rank certificate

After subtracting one column of ones, the remaining entries are four
times the sparse deviations. A proposed family of integer functionals
eliminates the selected earlier columns. The resulting square matrix
is upper triangular with nonzero diagonal.
-/
namespace Global29
open Exact Matrix Overlap Upper29

variable {r : ℕ} {g : Raw} {X : Sq 29} {R : FSet} {w : Fin r → I}
    {m : Mark}

noncomputable def square (X : Sq 29) (R : FSet) : Mat := mask R*defect X*mask R

theorem square_at (place : Place (gram X) R (g.mat r) w) (i j : Fin r) :
    square X R (w i) (w j) = 1+4*(value (g.col j) i:ℚ) := by
  rw [square,mul_mask,mask_mul,ite_eq_left (place.mem j),ite_eq_left (place.mem i),
    defect_eq,exposed place]

theorem zero_row (place : Place (gram X) R (g.mat r) w)
    {a : Fin r} (zero : g.col a=[]) (j : Fin r) :
    square X R (w a) (w j) = 1 := by
  have sy : (square X R)ᵀ=square X R := by
    unfold square
    have d : (defect X)ᵀ=defect X := by simp [defect,delta]
    rw [transpose_mul,transpose_mul,d,(mask_proj R).symm,Matrix.mul_assoc]
  have z : square X R (w a) (w j) = square X R (w j) (w a) :=
    congrArg (fun M : Mat => M (w j) (w a)) sy
  rw [z,square_at place,zero];simp [value,applySparse]

noncomputable def contrast (a : Fin r) (u : ℕ → ℤ) (k : Fin r) : ℚ :=
  (u k:ℚ) - if a=k then ∑ i : Fin r, (u i:ℚ) else 0

theorem contrast_dot (place : Place (gram X) R (g.mat r) w)
    {a : Fin r} (zero : g.col a=[]) (u : ℕ → ℤ)
    (out : ∀ k, r ≤ k → u k=0) (j : Fin r) :
    ∑ k : Fin r, contrast a u k * square X R (w k) (w j) =
      4*(applySparse u (g.col j):ℚ) := by
  have aux (k : Fin r) :
      contrast a u k * square X R (w k) (w j) =
        (u k:ℚ)*square X R (w k) (w j) -
        if a=k then (∑ i : Fin r, (u i:ℚ))*square X R (w k) (w j) else 0 := by
    rw [contrast,sub_mul,ite_mul,zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => aux k),Finset.sum_sub_distrib,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),zero_row place zero,mul_one,
    ← Finset.sum_sub_distrib,← sparse_lemma _ out,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [square_at place,Int.cast_mul]
  ring

structure TrialRows (m : Mark) (g : Raw) (r : ℕ) : Prop where
  point : m.point < r
  zero : g.col m.point=[]
  cols : ∀ i : Fin m.k, m.index r i < r
  diag : ∀ i : Fin m.k, applySparse (m.func r i) (g.col (m.index r i)) ≠ 0
  off : ∀ i j : Fin m.k, j < i → applySparse (m.func r i) (g.col (m.index r j)) = 0

namespace TrialRows

theorem read (point : m.point<r) (zero : g.col m.point=[])
    (yes : m.works g r = true) : TrialRows m g r := by
  simp only [Mark.works,every_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
  exact ⟨point,zero,fun i => (yes i i.isLt).1.1,fun i => (yes i i.isLt).1.2,
    fun i j lt => (yes i i.isLt).2 j lt⟩

def pivot (v : TrialRows m g r) : Fin (m.k+1) → Fin r :=
  Fin.cases ⟨m.point,v.point⟩ (fun i => ⟨m.index r i,v.cols i⟩)

noncomputable def transform (v : TrialRows m g r) : Matrix (Fin (m.k+1)) (Fin r) ℚ :=
  Matrix.of (Fin.cases (fun i => if v.pivot 0=i then 1 else 0)
    (fun j => contrast (v.pivot 0) (m.func r j)))

noncomputable def table (v : TrialRows m g r) (X : Sq 29) (R : FSet) (w : Fin r → I) :=
  v.transform * (square X R).submatrix w (w ∘ v.pivot)

theorem line (v : TrialRows m g r) (place : Place (gram X) R (g.mat r) w)
    (i : Fin m.k) (j : Fin (m.k+1)) :
    v.table X R w i.succ j = 4*(applySparse (m.func r i) (g.col (v.pivot j)):ℚ) := by
  rw [table,Matrix.mul_apply]
  change (∑ k, contrast (v.pivot 0) (m.func r i) k * square X R (w k) (w (v.pivot j))) = _
  apply contrast_dot place v.zero
  exact fun k h => ite_eq_right (not_lt.mpr h)

theorem triangular (v : TrialRows m g r) (place : Place (gram X) R (g.mat r) w) :
    (v.table X R w).IsUpperTriangular := by
  intro i j lt
  change j < i at lt
  induction i using Fin.cases with
  | zero => exact False.elim (not_lt.mpr (Fin.zero_le _) lt)
  | succ i =>
    rw [v.line place]
    induction j using Fin.cases with
    | zero =>
      have z : g.col (v.pivot 0)=[] := v.zero
      rw [z,applySparse,Int.cast_zero,mul_zero]
    | succ j =>
      have eq : (v.pivot j.succ).val=m.index r j := by simp [pivot]
      rw [eq,v.off i j (Fin.succ_lt_succ_iff.mp lt),Int.cast_zero,mul_zero]

theorem diagonal (v : TrialRows m g r) (place : Place (gram X) R (g.mat r) w)
    (i : Fin (m.k+1)) : v.table X R w i i ≠ 0 := by
  induction i using Fin.cases with
  | zero =>
    have eq : v.table X R w 0 0=1 := by
      rw [table,Matrix.mul_apply]
      change (∑ k, (if v.pivot 0=k then (1:ℚ) else 0) * square X R (w k) (w (v.pivot 0)))=1
      simp only [ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _)]
      exact zero_row place v.zero _
    exact eq.trans_ne one_ne_zero
  | succ i =>
    have eq : (v.pivot i.succ).val=m.index r i := by simp [pivot]
    rw [v.line place,eq]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast v.diag i)

theorem lower (v : TrialRows m g r) (place : Place (gram X) R (g.mat r) w) :
    m.k+1 ≤ height (defect X) R R := by
  have nz : IsUnit (v.table X R w) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      Matrix.det_of_isUpperTriangular (v.triangular place)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => v.diagonal place i
  have rank := Matrix.rank_of_isUnit _ nz
  rw [Fintype.card_fin] at rank
  rw [← rank]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _)

end TrialRows

#check TrialRows.lower
#print axioms TrialRows.lower
end Global29
