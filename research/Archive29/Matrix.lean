import Archive29.Profiles
import Exact.Pair

/-!
# From an actual sign matrix to class sums

Write U for the class incidence matrix, L for the diagonal of class
sizes, and G = d I + U B Uᵀ.  The compact inverse certificate checks
d C + B L C = t B.  It follows that G (t I - U C Uᵀ) = dt I.

If G = X Xᵀ and X is a square sign matrix, each column of P = Uᵀ X
therefore has C-energy (29 - d)t.  Its moment matrix is P Pᵀ = d L + L B L.
No external determinant label or positive-definiteness assertion is used.
-/

namespace Archive29.Row

open Archive27 (energy each_iff total_fin)

open Matrix Finset
open Exact (Sq Signs gram)

def G (a : Row) : Sq 29 := Matrix.of fun i j =>
  (if i = j then (a.shift:ℤ) else 0) + a.B (a.group i) (a.group j)

def assignment (a : Row) (i : Fin 29) : Fin a.m :=
  ⟨a.group i,Nat.mod_lt _ (Nat.succ_pos _)⟩

def U (a : Row) : Matrix (Fin 29) (Fin a.m) ℤ := Matrix.of fun i j =>
  if a.assignment i = j then 1 else 0

def L (a : Row) : Sq a.m := Matrix.diagonal fun i => a.size i

def block (a : Row) : Sq a.m := Matrix.of fun i j => a.B i j

def invMat (a : Row) : Sq a.m := Matrix.of fun i j => a.C i j

def K (a : Row) : Sq 29 := (a.t:ℤ) • (1 : Sq 29) - a.U * a.invMat * a.Uᵀ

def P (a : Row) (X : Sq 29) := a.Uᵀ * X

variable {a : Row}

theorem Structural.sizes (h : Structural a) (i : Fin a.m) : ∑ u, a.U u i = a.size i := by
  have g := h.counts
  simp only [groupsOK,each_iff,decide_eq_true_eq,total_fin] at g
  simpa only [U,of_apply,Fin.ext_iff,assignment] using g i

theorem Structural.incidence (h : Structural a) : a.Uᵀ * a.U = a.L := by
  ext i j
  rw [Matrix.mul_apply,L,Matrix.diagonal_apply]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl,← h.sizes i]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Matrix.transpose_apply,U,of_apply]
    split <;> simp
  · rw [ite_eq_right e]
    apply Finset.sum_eq_zero
    intro u _
    simp only [Matrix.transpose_apply,U,of_apply]
    split <;> split <;> simp
    rename_i h₁ h₂
    exact False.elim (e (h₁.symm.trans h₂))

theorem decomposition (a : Row) :
    a.G = (a.shift:ℤ) • (1 : Sq 29) + a.U * a.block * a.Uᵀ := by
  ext i j
  simp only [G,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,U,block,of_apply,ite_mul,mul_ite,
    zero_mul,mul_zero,mul_one,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem Structural.compact (h : Structural a) :
    (a.shift:ℤ) • a.invMat + a.block * a.L * a.invMat = (a.t:ℤ) • a.block := by
  have hq := h.inverse
  simp only [inverseOK,each_iff,decide_eq_true_eq,total_fin] at hq
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply]
  simpa only [Matrix.smul_apply,smul_eq_mul,invMat,block,L,Matrix.of_apply,
    Matrix.mul_diagonal] using hq i j

theorem Structural.inverse_id (h : Structural a) : a.G * a.K = ((a.shift:ℤ)*(a.t:ℤ)) • (1 : Sq 29) := by
  rw [decomposition,K]
  calc
    _ = ((a.shift:ℤ)*(a.t:ℤ)) • (1 : Sq 29) +
        ((a.t:ℤ) • (a.U * a.block * a.Uᵀ) -
         a.U * ((a.shift:ℤ) • a.invMat + a.block * a.L * a.invMat) * a.Uᵀ) := by
      rw [← h.incidence, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul]
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
      abel
    _ = _ := by rw [h.compact,Matrix.mul_smul,Matrix.smul_mul,sub_self,add_zero]

theorem flip_inverse {X Y : Sq 29} {d : ℤ} (hd : d ≠ 0)
    (h : X * Y = d • (1 : Sq 29)) : Y * X = d • (1 : Sq 29) := by
  have nd : X.det ≠ 0 := by
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at e
    intro z
    rw [z,zero_mul] at e
    exact pow_ne_zero _ hd e.symm
  have h₁ : X * (Y * X) = X * (d • (1 : Sq 29)) := by
    rw [← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  have h₂ := congrArg (fun Z => X.adjugate * Z) h₁
  simp only [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at h₂
  ext i j
  exact mul_left_cancel₀ nd (congrArg (fun Z : Sq 29 => Z i j) h₂)

variable {X : Sq 29}

theorem Structural.norm (h : Structural a) (hg : gram X = a.G) :
    (a.P X)ᵀ * (a.invMat * a.P X) =
      (a.t:ℤ) • gram Xᵀ - ((a.shift:ℤ)*(a.t:ℤ)) • (1 : Sq 29) := by
  have nz : (a.shift:ℤ)*(a.t:ℤ) ≠ 0 := by
    apply mul_ne_zero
    · have := h.dpos;omega
    · have := h.tpos;omega
  have e : (Xᵀ * a.K) * X = ((a.shift:ℤ)*(a.t:ℤ)) • (1 : Sq 29) := by
    apply flip_inverse nz
    rw [← Matrix.mul_assoc,← gram,hg,h.inverse_id]
  simp only [K,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc] at e
  simp only [P,gram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [← e]
  abel

theorem Structural.column_energy (h : Structural a) (s : Signs X) (hg : gram X = a.G) (j : Fin 29) :
    energy a.C (fun i => a.P X i j) = a.goal := by
  have e := congrArg (fun Z : Sq 29 => Z j j) (h.norm hg)
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
    Exact.gram_diag (Exact.trans_sign s),Matrix.mul_apply,Matrix.transpose_apply,
    invMat,Matrix.of_apply,Finset.mul_sum] at e
  calc
    _ = ∑ i : Fin a.m, ∑ k : Fin a.m, a.P X i j * (a.C i k * a.P X k j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [e,goal];ring

theorem Structural.moment_id (h : Structural a) (hg : gram X = a.G) :
    a.P X * (a.P X)ᵀ = (a.shift:ℤ) • a.L + a.L * a.block * a.L := by
  have e : a.P X * (a.P X)ᵀ = a.Uᵀ * gram X * a.U := by
    simp only [P,gram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [e,hg,decomposition,← h.incidence]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc]

theorem Structural.moments (h : Structural a) (hg : gram X = a.G) (i j : Fin a.m) :
    ∑ k : Fin 29, a.P X i k * a.P X j k = a.moment i j := by
  have e := congrArg (fun Z : Sq a.m => Z i j) (h.moment_id hg)
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at e
  rw [e,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,L,Matrix.diagonal_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,block,Matrix.of_apply,moment]
  by_cases he : i = j
  · simp only [he,ite_true]
    ring
  · rw [ite_eq_right he,ite_eq_right (show i.val ≠ j.val from mt Fin.ext he)]
    ring

theorem Structural.target_id (h : Structural a) (hg : gram X = a.G) :
    ∑ k : Fin 29, energy a.D (fun i => a.P X i k) = a.target := by
  simp only [energy,target,total_fin]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← h.moments hg i j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Structural.profile (h : Structural a) (s : Signs X) (j : Fin 29) :
    a.descriptor.Profile (fun i => a.P X i j) := by
  intro i
  have elem : ∑ u, a.U u i = a.descriptor.size i := h.sizes i
  let f (u : Fin 29) : ℕ := if a.assignment u = i ∧ X u j = 1 then 1 else 0
  refine ⟨∑ u, f u, ?_, ?_⟩
  · rw [Nat.cast_sum,← elem]
    refine Finset.sum_le_sum (fun u _ => ?_)
    by_cases e : a.assignment u = i
    · simp only [f,e,true_and,U,of_apply]
      split <;> simp
    · simp [f,e,U]
  · change a.P X i j = _
    rw [Nat.cast_sum,← elem,Finset.mul_sum,← Finset.sum_sub_distrib,P,Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Matrix.transpose_apply]
    rcases s u j with t|t <;> by_cases e : a.assignment u = i <;> simp [f,e,t,U]

/-- Excludes the actual Gram matrix of every square sign matrix, with no
    hypothesis on its determinant. -/
theorem exclude (a : Row) (ok : a.ok = true) (s : Signs X) : gram X ≠ a.G := by
  intro hg
  have h := valid ok
  have b := h.toStructural
  exact h.impossible (fun j i => a.P X i j) (b.profile s) (b.column_energy s hg)
    (b.target_id hg)

#print axioms exclude

end Archive29.Row
