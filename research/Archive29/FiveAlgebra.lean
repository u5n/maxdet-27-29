import Types29.Basic
import Archive29.Matrix

/-!
# Necessary column conditions for the four five-class leaves

All formulas are integral. The energy and pairing identity is obtained
by a compact 5 by 5 inverse certificate. Every actual column belongs to
a product of five small arithmetic progressions.
-/
namespace Types29.Five
open Exact Matrix Finset
open Archive27 (each each_iff)

abbrev Vector := J → ℤ

def aggregate (X : Sq 29) (f : I → J) := (inc f)ᵀ * X

def values (X : Sq 29) (f : I → J) (j : I) : Vector :=
  fun a => aggregate X f a j

def score (Q : Sq 5) (u v : Vector) : ℤ :=
  ∑ i, ∑ j, u i * (Q i j * v j)

def moment (s : Vector) (C : Sq 5) (a b : J) :=
  (if a=b then 28*s a else 0) + s a*C a b*s b

def Certificate (s : Vector) (C Q : Sq 5) (t : ℤ) : Prop :=
  (28:ℤ) • Q + C * diagonal s * Q = t • C

variable {X : Sq 29} {f : I → J} {s : Vector} {C Q : Sq 5} {t : ℤ}

theorem moments (h : Model X f s C) (a b : J) :
    ∑ k, values X f k a * values X f k b = moment s C a b := by
  have e : aggregate X f * (aggregate X f)ᵀ =
      (28:ℤ) • diagonal s + diagonal s * C * diagonal s := by
    have u : aggregate X f * (aggregate X f)ᵀ = (inc f)ᵀ * gram X * inc f := by
      simp only [aggregate,gram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [u,h.gram_eq,← h.counts,← inc_gram]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_assoc]
  have k := congrArg (fun A : Sq 5 => A a b) e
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

abbrev Check := ℤ → ℤ → ℤ → ℤ → ℤ → Bool

def test (s : Vector) (F : Check) :=
  each (fun i => each (fun j => each (fun k => each (fun l => each (fun m =>
    F (coord (s 0) i) (coord (s 1) j) (coord (s 2) k) (coord (s 3) l) (coord (s 4) m))
    ((s 4).toNat+1)) ((s 3).toNat+1)) ((s 2).toNat+1)) ((s 1).toNat+1)) ((s 0).toNat+1)

theorem tested (h : Model X f s C) {F : Check} (g : test s F = true) (a : I) :
    F (values X f a 0) (values X f a 1) (values X f a 2)
      (values X f a 3) (values X f a 4) = true := by
  simp only [test,each_iff] at g
  obtain ⟨i,hi⟩ := index h a 0
  obtain ⟨j,hj⟩ := index h a 1
  obtain ⟨k,hk⟩ := index h a 2
  obtain ⟨l,hl⟩ := index h a 3
  obtain ⟨m,hm⟩ := index h a 4
  rw [← hi,← hj,← hk,← hl,← hm]
  exact g i j k l m

def dot5 (Q : Sq 5) (i : J) (a b c d e : ℤ) :=
  Q i 0 * a + Q i 1 * b + Q i 2 * c + Q i 3 * d + Q i 4 * e

def quadratic (Q : Sq 5) (a b c d e : ℤ) :=
  a * dot5 Q 0 a b c d e + b * dot5 Q 1 a b c d e + c * dot5 Q 2 a b c d e +
  d * dot5 Q 3 a b c d e + e * dot5 Q 4 a b c d e

theorem quadratic_eq (Q : Sq 5) (v : Vector) :
    quadratic Q (v 0) (v 1) (v 2) (v 3) (v 4) = score Q v v := by
  simp only [quadratic,dot5,score,Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num
  ring

#print axioms pairing
#print axioms tested

end Types29.Five
