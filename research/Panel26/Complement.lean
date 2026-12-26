import Panel26.Basic

/-!
# Half the integral complement of a partial Hadamard matrix

Set the distinguished column to zero. The 26 selected rows now have
squared norm 28 and are mutually orthogonal. On the remaining columns
D = (28 I − YᵀY) / 2 is integral. For k away from the distinguished
column the k-th row of D is a kernel vector with squared norm 14.
The factor 2 is verified entrywise before any division is used.
-/

namespace Panel26.Complement

open Exact Matrix Finset
open Exact.Panel (inner)

variable {X : Sq 29} {T : SetN 29} {i j k l : I}

structure Data (X : Sq 29) (T : SetN 29) (j : I) : Prop where
  signs : Signs X
  size : T.card = 26
  plain : Flat.Plain (gram X) T 1
  column : ∀ i ∈ T, X i j = 1

theorem Data.entry (h : Data X T j) (hi : i ∈ T) (hl : l ∈ T) :
    gram X i l = (if l=i then 28 else 0) + 1 := by
  by_cases e : l=i
  · subst l;rw [gram_diag h.signs,ite_eq_left rfl];decide
  · rw [h.plain i hi l hl (Ne.symm e),ite_eq_right e,zero_add]

def cut (j : I) (v : Row) : Row := fun l => if l=j then 0 else v l

theorem Data.cut_dot (h : Data X T j) (hi : i ∈ T) (v : Row) :
    cut j (X i) ⬝ᵥ v = X i ⬝ᵥ v - v j := by
  have e (a : I) : cut j (X i) a * v a =
      X i a * v a - if a=j then v j else 0 := by
    by_cases q : a=j
    · subst a;simp [cut,h.column i hi]
    · simp [cut,q]
  simp only [dotProduct,e,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]

theorem Data.even (h : Data X T j) (k l : I) : 2 ∣ inner X T k l := by
  have e : 2 ∣ ∑ a ∈ T, (X a k * X a l - 1) := by
    apply Finset.dvd_sum
    intro a _
    rcases pm_mul (h.signs a k) (h.signs a l) with z|z <;> rw [z] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_const,h.size,nsmul_eq_mul] at e
  unfold inner
  omega

def D (X : Sq 29) (T : SetN 29) (j k : I) : Row := fun l =>
  (if l=k then 14 else 0) - (if l=j then 0 else inner X T k l / 2)

theorem at_special (X : Sq 29) (T : SetN 29) (hk : k ≠ j) : D X T j k j = 0 := by
  simp [D,hk.symm]

theorem Data.diagonal (h : Data X T j) (hk : k ≠ j) : D X T j k k = 1 := by
  have e (a : I) : X a k * X a k = 1 := pm_sq (h.signs a k)
  simp [D,inner,e,h.size,hk]

theorem Data.twice (h : Data X T j) (k l : I) :
    2 * D X T j k l =
      (if l=k then 28 else 0) - ∑ a ∈ T, X a k * cut j (X a) l := by
  have e := h.even k l
  by_cases eq : l=j
  · simp only [D,cut,ite_eq_left eq,mul_zero,Finset.sum_const_zero]
    split <;> decide
  · simp only [D,cut,ite_eq_right eq]
    unfold inner at *
    split <;> omega

theorem Data.action (h : Data X T j) (k : I) (v : Row) :
    2 * (D X T j k ⬝ᵥ v) =
      28 * v k - ∑ i ∈ T, X i k * (X i ⬝ᵥ v - v j) := by
  have step (a : I) : 2 * (D X T j k a * v a) =
      (if a=k then 28 * v k else 0) -
      ∑ i ∈ T, X i k * (cut j (X i) a * v a) := by
    rw [← mul_assoc,h.twice,sub_mul,Finset.sum_mul]
    simp only [mul_assoc]
    by_cases e : a=k
    · subst a;simp
    · simp [e]
  rw [dotProduct,Finset.mul_sum]
  simp only [step,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum,← dotProduct,h.cut_dot ha]

theorem Data.kernel (h : Data X T j) (k : I) (hi : i ∈ T) :
    X i ⬝ᵥ D X T j k = 0 := by
  have e : ∑ a ∈ T, X a k * (X a ⬝ᵥ X i - X i j) = 28 * X i k := by
    have q (a : I) (ha : a ∈ T) : X a k * (X a ⬝ᵥ X i - X i j) =
        if i=a then 28 * X i k else 0 := by
      rw [show X a ⬝ᵥ X i = gram X a i by rfl,h.entry ha hi,h.column _ hi]
      by_cases z : i=a
      · subst a;simp [mul_comm]
      · simp [z]
    rw [Finset.sum_congr rfl q]
    simp [hi]
  have t := h.action k (X i)
  rw [e,sub_self] at t
  rw [dotProduct_comm]
  exact (mul_eq_zero.mp t).resolve_left (by decide)

theorem Data.inner_product (h : Data X T j) (k : I) (hl : l ≠ j) :
    D X T j k ⬝ᵥ D X T j l = 14 * D X T j l k := by
  have q := h.action k (D X T j l)
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [h.kernel l hi,at_special X T hl,sub_zero,mul_zero]),sub_zero] at q
  omega

theorem Data.norm (h : Data X T j) (hk : k ≠ j) :
    D X T j k ⬝ᵥ D X T j k = 14 := by
  rw [h.inner_product k hk,h.diagonal hk,mul_one]

end Panel26.Complement
