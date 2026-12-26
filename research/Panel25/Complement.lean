import Panel25.Basic

/-!
# The integral complement on 25 rows

Delete the constant column by setting its entries to zero. The selected
rows are now orthogonal of squared norm 28. On the 28 remaining
coordinates the complement has diagonal three and square equal to
28 times itself.
-/
namespace Panel25

open Exact Matrix Finset Panel26
open Exact.Panel (inner col)

variable {X : Sq 29} {T : SetN 29} {i j k l : I}

theorem Full.entry (h : Full X T j) (hi : i ∈ T) (hl : l ∈ T) :
    gram X i l = (if l=i then 28 else 0) + 1 := by
  by_cases e : l=i
  · subst l;rw [gram_diag h.signs,ite_eq_left rfl];decide
  · rw [h.plain i hi l hl (Ne.symm e),ite_eq_right e,zero_add]

def cut (j : I) (v : Row) : Row := fun l => if l=j then 0 else v l

theorem Full.cut_dot (h : Full X T j) (hi : i ∈ T) (v : Row) :
    cut j (X i) ⬝ᵥ v = X i ⬝ᵥ v - v j := by
  have e (a : I) : cut j (X i) a * v a =
      X i a * v a - if a=j then v j else 0 := by
    by_cases q : a=j
    · subst a;simp [cut,h.column i hi]
    · simp [cut,q]
  simp only [dotProduct,e,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]

def D (X : Sq 29) (T : SetN 29) (j k : I) : Row := fun l =>
  (if l=k then 28 else 0) - (if l=j then 0 else inner X T k l)

theorem at_special (X : Sq 29) (T : SetN 29) (hk : k ≠ j) : D X T j k j = 0 := by
  simp [D,hk.symm]

theorem Full.diagonal (h : Full X T j) (hk : k ≠ j) : D X T j k k = 3 := by
  have e (a : I) : X a k * X a k = 1 := pm_sq (h.signs a k)
  simp [D,inner,e,h.size,hk]

theorem Full.action (h : Full X T j) (k : I) (v : Row) :
    D X T j k ⬝ᵥ v =
      28 * v k - ∑ i ∈ T, X i k * (X i ⬝ᵥ v - v j) := by
  have step (a : I) : D X T j k a * v a =
      (if a=k then 28 * v k else 0) -
      ∑ i ∈ T, X i k * (cut j (X i) a * v a) := by
    rw [D]
    by_cases t : a=j
    · subst a
      by_cases b : j=k
      · subst k;simp [cut]
      simp [cut,b]
    rw [ite_eq_right t,inner,sub_mul,Finset.sum_mul]
    simp only [mul_assoc,cut,ite_eq_right t]
    by_cases e : a=k
    · subst a;simp
    · simp [e]
  rw [dotProduct]
  simp only [step,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum,← dotProduct,h.cut_dot ha]

theorem Full.kernel (h : Full X T j) (k : I) (hi : i ∈ T) :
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
  exact t

theorem Full.inner_product (h : Full X T j) (k : I) (hl : l ≠ j) :
    D X T j k ⬝ᵥ D X T j l = 28 * D X T j l k := by
  have q := h.action k (D X T j l)
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [h.kernel l hi,at_special X T hl,sub_zero,mul_zero]),sub_zero] at q
  exact q

theorem Full.norm (h : Full X T j) (hk : k ≠ j) :
    D X T j k ⬝ᵥ D X T j k = 84 := by
  rw [h.inner_product k hk,h.diagonal hk]; decide

end Panel25
