import Archive27.Witness

/-!
# Three signed contrasts for the surviving Gram

Let F contain the three differences between a block of seven rows and
the block of six. For W = F X and R = 49 I − 12 J, the explicit inverse
identity gives Wᵀ R W = 637 (Xᵀ X − 24 I). The rest of the argument
needs no hypothesis about a search catalogue.
-/

namespace Archive27.Contrast

open Matrix Finset
open Exact (Sq gram Signs)

abbrev Tri := Matrix (Fin 3) (Fin 27) ℤ
abbrev Triple := Fin 3 → ℤ

def cell (i j : ℕ) : ℤ :=
  if i = j / 7 then 1 else if j / 7 = 3 then -1 else 0

def coeff (i j : ℕ) : ℤ := if i = j then 37 else -12

def F : Tri := Matrix.of fun i j => cell i j

def R : Sq 3 := Matrix.of fun i j => coeff i j

def W (X : Sq 27) := F * X

def signature (X : Sq 27) (j : Fin 27) : Triple := fun i => W X i j

def score (x y : Triple) : ℤ :=
  49 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) -
    12 * (x 0 + x 1 + x 2) * (y 0 + y 1 + y 2)

private def win (i j : ℕ) : ℤ :=
  if i = j then 27 else if i / 7 = j / 7 then 3 else -1

private def kernelEntry (i j : ℕ) : ℤ :=
  (if i = j then 637 else 0) -
    total (fun u => cell u i * total (fun v => coeff u v * cell v j) 3) 3

private def K : Sq 27 := Matrix.of fun i j => kernelEntry i j

private theorem kernel_shape :
    K = (637:ℤ) • (1 : Sq 27) - Fᵀ * (R * F) := by
  ext i j
  simp only [K,kernelEntry,F,R,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,total_fin,
    Fin.ext_iff,mul_ite,mul_one,mul_zero]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
private theorem kernel_identity : winner * K = (24*637:ℤ) • (1 : Sq 27) := by
  have cert : each (fun i => each (fun j => decide
      (total (fun k => win i k * kernelEntry k j) 27 =
        if i = j then 24*637 else 0)) 27) 27 = true := by decide +kernel
  simp only [each_iff,decide_eq_true_eq,total_fin,win] at cert
  ext i j
  simp only [winner,K,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,Fin.ext_iff,mul_ite,mul_one,mul_zero]
  exact cert i j

variable {X : Sq 27}

theorem metric (hg : gram X = winner) :
    (W X)ᵀ * (R * W X) = (637:ℤ) • gram Xᵀ - (24*637:ℤ) • (1 : Sq 27) := by
  have e : (Xᵀ * K) * X = (24*637:ℤ) • (1 : Sq 27) := by
    apply Row.flip_inverse (by decide)
    rw [← Matrix.mul_assoc,← gram,hg,kernel_identity]
  simp only [kernel_shape,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.mul_assoc] at e
  simp only [W,gram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [← e]
  abel

private theorem metric_entry (M : Tri) (i j : Fin 27) :
    score (fun r => M r i) (fun r => M r j) = (Mᵀ * (R * M)) i j := by
  simp only [score,Matrix.mul_apply,Matrix.transpose_apply,R,Matrix.of_apply,coeff,
    Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num
  ring

theorem score_eq (hg : gram X = winner) (i j : Fin 27) :
    score (signature X i) (signature X j) =
      637 * gram Xᵀ i j - (if i = j then 24*637 else 0) := by
  unfold signature
  rw [metric_entry,metric hg,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,smul_eq_mul,mul_ite,mul_one,mul_zero]

theorem score_self (hg : gram X = winner) (s : Signs X) (j : Fin 27) :
    score (signature X j) (signature X j) = 1911 := by
  rw [score_eq hg,Exact.gram_diag (Exact.trans_sign s),ite_eq_left rfl]
  decide

theorem bounded (s : Signs X) (j : Fin 27) (i : Fin 3) :
    |signature X j i| ≤ 13 := by
  have weight : ∀ k : Fin 3, (∑ u, |F k u|) = 13 := by decide +kernel
  unfold signature W
  rw [Matrix.mul_apply,← weight i]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro u _
  rcases s u j with e|e <;> simp [e]

theorem total_residue (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (j : Fin 27) :
    (signature X j 0 + signature X j 1 + signature X j 2) % 4 = 3 := by
  have m : ∀ u : Fin 27, 4 ∣ (F 0 u + F 1 u + F 2 u - 1) := by decide +kernel
  have q := Exact.pm_mod (fun u => X u j) Finset.univ (fun u => s u j)
  rw [h,Finset.card_univ,Fintype.card_fin] at q
  have r : 4 ∣ signature X j 0 + signature X j 1 + signature X j 2 - ∑ u, X u j := by
    unfold signature W
    simp only [Matrix.mul_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro u _
    have d := dvd_mul_of_dvd_left (m u) (X u j)
    simpa only [sub_mul,add_mul,one_mul] using d
  omega

set_option maxHeartbeats 100000000 in
private theorem diagonal : ∀ i : Fin 3, (F * winner * Fᵀ) i i = 651 := by
  have cert : each (fun i => decide
      (total (fun j => total (fun k => cell i k * win k j) 27 * cell i j) 27 = 651)) 3 =
          true := by decide +kernel
  simp only [each_iff,decide_eq_true_eq,total_fin,win] at cert
  intro i
  simp only [Matrix.mul_apply,F,winner,Matrix.of_apply,Matrix.transpose_apply,Fin.ext_iff]
  exact cert i

theorem axis_moment (hg : gram X = winner) (i : Fin 3) :
    ∑ j, signature X j i * signature X j i = 651 := by
  have e : W X * (W X)ᵀ = F * winner * Fᵀ := by
    rw [← hg]
    simp only [W,gram,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← diagonal i,← e,Matrix.mul_apply]
  rfl

end Archive27.Contrast
