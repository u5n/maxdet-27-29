import Panel25.Basic
import Panel25.Kernel

/-!
# Exact minor inequalities on the projected four rows

We bound successive determinant ratios over a fixed prefix using the
Desnanot–Jacobi identity already proved in Exact.Search.
-/

namespace Panel25
open Exact Matrix

def V.row (u : V) : Fin 4 → ℤ := ![u.a,u.b,u.c,u.d]
def table (r : Fin 4 → V) : Sq 4 := Matrix.of fun i => (r i).row
def metric (r : Fin 4 → V) : Sq 4 := Matrix.of fun i j => (r i).ip (r j)
def High (x y z w : V) := limit ≤ |vol4 x y z w|

theorem vol_det (x y z w : V) :
    (table ![x,y,z,w]).det = vol4 x y z w := by
  rw [det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [table,V.row,Fin.succAbove,Fin.succ]
  unfold vol4 det3
  ring

theorem V.symm (x y : V) : x.ip y = y.ip x := by unfold V.ip;ring
theorem metric_symm (r : Fin 4 → V) : (metric r)ᵀ = metric r := by
  ext i j
  exact V.symm _ _

def weights : Fin 4 → ℤ := ![212,212,212,1]
theorem metric_eq (r : Fin 4 → V) :
    metric r = table r * diagonal weights * (table r)ᵀ := by
  ext i j
  change (r i).ip (r j) = _
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  norm_num [Matrix.mul_diagonal, transpose_apply, table, of_apply, weights, V.row, V.ip,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
  ring

theorem metric_pos {r : Fin 4 → V} (h : (table r).det ≠ 0) :
    (metric r).PosDef := by
  have t : (table r)ᵀ.det ≠ 0 := by rwa [det_transpose]
  have inj : Function.Injective (fun v => v ᵥ* table r) := by
    intro u v he
    apply Matrix.mulVec_injective_of_det_ne_zero t
    rwa [mulVec_transpose, mulVec_transpose]
  have p := (Matrix.PosDef.diagonal (d:=weights) (by decide)).mul_mul_conjTranspose_same inj
  rw [metric_eq]
  simpa using p

theorem metric_det (r : Fin 4 → V) :
    (metric r).det = (table r).det ^ 2 * 212 ^ 3 := by
  rw [metric_eq, det_mul, det_mul, det_transpose, det_diagonal, Fin.prod_univ_four]
  change _ * (212 * 212 * 212 * 1) * _ = _
  ring

variable {x y z w : V}

theorem High.metric (h : High x y z w) :
    (Panel25.metric ![x,y,z,w]).PosDef ∧ target ≤ (Panel25.metric ![x,y,z,w]).det := by
  unfold High at h
  constructor
  · apply metric_pos
    rw [vol_det]
    exact abs_pos.mp ((by decide : 0 < limit).trans_le h)
  · rw [metric_det, vol_det]
    have hh := pow_le_pow_left₀ (by decide : 0 ≤ limit) h 2
    rw [sq_abs] at hh
    exact mul_le_mul_of_nonneg_right hh (by decide)

theorem metric_two (r : Fin 4 → V) {i j : Fin 4} (ne : i ≠ j) :
    vol (metric r) {i,j} = area (r i) (r j) := by
  rw [vol_pair _ ne]
  unfold metric area V.N
  simp only [of_apply]
  rw [V.symm (r j) (r i)]

theorem metric_three (r : Fin 4 → V) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vol (metric r) {i,j,k} = mass (r i) (r j) (r k) := by
  let f : Fin 3 → Fin 4 := ![i,j,k]
  have inj : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
  have eq := fringe_eq (metric r) ∅ {i,j,k} f (by simp) inj (by
    intro l
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨t,rfl⟩
      fin_cases t
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl))
  rw [← eq,fringe]
  let e := (Equiv.emptySum (↥(∅ : SetN 4)) (Fin 3)).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  change (Matrix.of (fun a b : Fin 3 => (r (f a)).ip (r (f b)))).det = _
  rw [det_fin_three]
  norm_num [f]
  unfold mass area V.N
  rw [V.symm (r j) (r i), V.symm (r k) (r i), V.symm (r k) (r j)]
  ring

end Panel25
