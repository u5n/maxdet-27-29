import Six29.Basic
import Archive29.Matrix

/-!
# Necessary column conditions for the forty-one six-class leaves

All formulas are integral. The energy and pairing identity is obtained
by a compact 6 by 6 inverse certificate. Every actual column belongs to
a product of six small arithmetic progressions.
-/
namespace Six29.Shell
open Exact Matrix Finset
open Archive27 (each each_iff)

abbrev Vector := J → ℤ

def aggregate (X : Sq 29) (f : I → J) := (inc f)ᵀ * X

def values (X : Sq 29) (f : I → J) (j : I) : Vector :=
  fun a => aggregate X f a j

def score (Q : Sq 6) (u v : Vector) : ℤ :=
  ∑ i, ∑ j, u i * (Q i j * v j)

def moment (s : Vector) (C : Sq 6) (a b : J) :=
  (if a=b then 28*s a else 0) + s a*C a b*s b

def Certificate (s : Vector) (C Q : Sq 6) (t : ℤ) : Prop :=
  (28:ℤ) • Q + C * diagonal s * Q = t • C

variable {X : Sq 29} {f : I → J} {s : Vector} {C Q : Sq 6} {t : ℤ}

theorem moments (h : Model X f s C) (a b : J) :
    ∑ k, values X f k a * values X f k b = moment s C a b := by
  have e : aggregate X f * (aggregate X f)ᵀ =
      (28:ℤ) • diagonal s + diagonal s * C * diagonal s := by
    have u : aggregate X f * (aggregate X f)ᵀ = (inc f)ᵀ * gram X * inc f := by
      simp only [aggregate,gram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [u,h.gram_eq,← h.counts,← inc_gram]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_assoc]
  have k := congrArg (fun A : Sq 6 => A a b) e
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at k
  unfold values
  rw [k,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,moment]
  by_cases eq : a=b
  · rw [ite_eq_left eq,ite_eq_left eq]
  rw [ite_eq_right eq,ite_eq_right eq,mul_zero]

theorem pairing (h : Model X f s C) (ok : Certificate s C Q t) (nz : t ≠ 0)
    (j k : I) :
    score Q (values X f j) (values X f k) =
      t * gram Xᵀ j k - 28*t*(if j=k then 1 else 0) := by
  let U := inc f
  let K := t • (1 : Sq 29) - U * Q * Uᵀ
  have compact : (28:ℤ) • Q + C * (Uᵀ * U) * Q = t • C := by
    rw [show Uᵀ*U=diagonal s by rw [← h.counts,← inc_gram]]
    exact ok
  have b : gram X * K = (28*t) • (1 : Sq 29) := by
    rw [h.gram_eq]
    change ((28:ℤ) • (1 : Sq 29) + U * C * Uᵀ) * K = _
    calc
      _ = (28*t) • (1 : Sq 29) +
          (t • (U*C*Uᵀ) - U*((28:ℤ) • Q + C*(Uᵀ*U)*Q)*Uᵀ) := by
        unfold K
        rw [Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
          Matrix.one_mul,smul_smul]
        simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,
          Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
        abel
      _ = _ := by rw [compact,Matrix.mul_smul,Matrix.smul_mul,sub_self,add_zero]
  have e : (Xᵀ * K) * X = (28*t) • (1 : Sq 29) := by
    apply Archive29.Row.flip_inverse (mul_ne_zero (by decide) nz)
    rw [← Matrix.mul_assoc,← gram,b]
  simp only [K,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.mul_assoc] at e
  have u : (aggregate X f)ᵀ * (Q * aggregate X f) =
      t • gram Xᵀ - (28*t) • (1 : Sq 29) := by
    simp only [aggregate,gram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    unfold U at e
    rw [← e]
    abel
  have eq := congrArg (fun A : Sq 29 => A j k) u
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum] at eq
  exact eq

theorem energy (h : Model X f s C) (ok : Certificate s C Q t) (nz : t ≠ 0)
    (j : I) : score Q (values X f j) (values X f j) = t := by
  rw [pairing h ok nz,Exact.gram_diag (Exact.trans_sign h.signs),ite_eq_left rfl]
  ring

theorem class_sum (X : Sq 29) (f : I → J) (j : I) (a : J) :
    values X f j a = ∑ i ∈ members f a, X i j := by
  simp [values,aggregate,Matrix.mul_apply,inc,members,Finset.sum_filter]

theorem sum_values (X : Sq 29) (f : I → J) (j : I) :
    ∑ a, values X f j a = ∑ i, X i j := by
  simp only [class_sum,members,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

def coord (z : ℤ) (i : ℕ) := 2*(i:ℤ)-z

theorem index (h : Model X f s C) (j : I) (a : J) :
    ∃ i : Fin ((s a).toNat+1), coord (s a) i = values X f j a := by
  let P := fun i => if X i j = 1 then (1:ℕ) else 0
  have u : ∑ i ∈ members f a, P i ≤ (members f a).card := by
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_ : ∀ i ∈ members f a, P i ≤ 1)) ?_
    · unfold P
      split <;> decide
    simp
  have card : s a = ((members f a).card : ℤ) := by rw [← h.counts];rfl
  refine ⟨⟨∑ i ∈ members f a, P i,by rw [card];omega⟩,?_⟩
  rw [class_sum,coord]
  change 2*((∑ i ∈ members f a,P i:ℕ):ℤ) - s a = _
  rw [card]
  simp only [Nat.cast_sum,Finset.mul_sum]
  rw [show ((members f a).card : ℤ) = ∑ _i ∈ members f a, (1:ℤ) by simp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases h.signs i j with z|z <;> simp [P,z]

#print axioms pairing
#print axioms moments

end Six29.Shell
