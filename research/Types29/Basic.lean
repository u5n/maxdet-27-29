import Exact.Search

/-!
# Five-class compression of a normalized Gram matrix
-/
namespace Types29
open Exact Matrix

abbrev I := Fin 29
abbrev J := Fin 5

def members (f : I → J) (a : J) : SetN 29 := Finset.univ.filter (fun i => f i = a)
def sizes (f : I → J) : J → ℤ := fun a => (members f a).card
def inc (f : I → J) : Matrix I J ℤ := Matrix.of fun i a => if f i = a then 1 else 0

structure Model (X : Sq 29) (f : I → J) (s : J → ℤ) (C : Sq 5) : Prop where
  signs : Signs X
  nz : X.det ≠ 0
  counts : sizes f = s
  gram_eq : gram X = (28:ℤ) • (1 : Sq 29) + inc f * C * (inc f)ᵀ

theorem inc_gram (f : I → J) : (inc f)ᵀ * inc f = diagonal (sizes f) := by
  ext a b
  rw [Matrix.mul_apply,diagonal_apply]
  by_cases h : a = b
  · subst b
    have k (i : I) : (inc f)ᵀ a i * inc f i a =
        (if f i = a then 1 else (0:ℤ)) := by
      by_cases u : f i = a <;> simp [inc,u]
    rw [Finset.sum_congr rfl (fun i _ => k i),ite_eq_left rfl,← Finset.sum_filter]
    simp [sizes,members]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro i _
  by_cases k : f i = a
  · simp [inc,k,h]
  simp [inc,k]

theorem entry (f : I → J) (C : Sq 5) (i j : I) :
    (inc f * C * (inc f)ᵀ) i j = C (f i) (f j) := by
  simp only [Matrix.mul_apply,inc,of_apply,transpose_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,mul_ite,mul_one,mul_zero]

def s320 : J → ℤ := ![18,4,3,3,1]
def C320 : Sq 5 :=
  !![1,1,1,1,1;
     1,1,1,1,-3;
     1,1,1,5,1;
     1,1,5,1,1;
     1,-3,1,1,1]

def s323 : J → ℤ := ![19,4,3,2,1]
def C323 : Sq 5 :=
  !![1,1,1,1,1;
     1,1,-3,1,1;
     1,-3,1,-3,1;
     1,1,-3,1,-3;
     1,1,1,-3,1]

def s328 : J → ℤ := ![16,5,4,3,1]
def C328 : Sq 5 :=
  !![1,1,1,1,1;
     1,1,1,1,-3;
     1,1,1,-3,1;
     1,1,-3,1,1;
     1,-3,1,1,1]

def s335 : J → ℤ := ![19,4,3,2,1]
def C335 : Sq 5 :=
  !![1,1,1,1,1;
     1,1,-3,1,1;
     1,-3,1,1,1;
     1,1,1,1,-3;
     1,1,1,-3,1]

end Types29
