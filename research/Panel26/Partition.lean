import Panel26.Complement

/-!
# A complete decomposition of the 28 remaining positions

A row of squared norm 14 must vanish somewhere away from j. The two
rows corresponding to this zero are orthogonal. Bessel's inequality
for these rows leaves a pointwise budget of one at each position.
The sum is tight, so each budget is attained.
-/

namespace Panel26.Complement
open Exact Matrix Finset

variable {X : Sq 29} {T : SetN 29} {i j k l : I}

theorem off_count (j : I) : ∑ i : I, (if i=j then (0:ℤ) else 1) = 28 := by
  have e (i : I) : (if i=j then (0:ℤ) else 1) = 1 - (if i=j then 1 else 0) := by
    split <;> decide
  simp [e,Finset.sum_sub_distrib,I]

private theorem missing (v : Row) (j : I) (n : v ⬝ᵥ v = 14) :
    ∃ l, l ≠ j ∧ v l = 0 := by
  by_contra! h
  have e : 28 ≤ v ⬝ᵥ v := by
    rw [← off_count j,dotProduct]
    apply Finset.sum_le_sum
    intro i _
    by_cases u : i=j
    · rw [ite_eq_left u]
      exact mul_self_nonneg _
    · rw [ite_eq_right u]
      have z : 0 < v i * v i := mul_self_pos.mpr (h i u)
      omega
  omega

private theorem budget {p q u : Row} {a b : ℤ}
    (pp : p ⬝ᵥ p = 14) (qq : q ⬝ᵥ q = 14) (uu : u ⬝ᵥ u = 14)
    (pq : p ⬝ᵥ q = 0) (up : u ⬝ᵥ p = 14*a) (uq : u ⬝ᵥ q = 14*b) :
    a*a + b*b ≤ 1 := by
  have qp := (dotProduct_comm q p).trans pq
  have pu := (dotProduct_comm p u).trans up
  have qu := (dotProduct_comm q u).trans uq
  let v := u - a • p - b • q
  have z : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  simp only [v,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,pp,qq,uu,pq,qp,up,uq,pu,qu] at z
  linarith only [z]

private theorem split_unit {a b : ℤ} (h : a*a+b*b = 1) :
    (PM a ∧ b = 0) ∨ (a = 0 ∧ PM b) := by
  have m : a*a = 0 ∨ a*a = 1 := by
    have u := mul_self_nonneg a
    have v := mul_self_nonneg b
    omega
  rcases m with z|z
  · have q : b*b = 1 := by omega
    rw [mul_eq_zero,or_self] at z
    rw [← sq,sq_eq_one_iff] at q
    exact .inr ⟨z,q⟩
  · have q : b*b = 0 := by omega
    rw [mul_eq_zero,or_self] at q
    rw [← sq,sq_eq_one_iff] at z
    exact .inl ⟨z,q⟩

theorem Data.pair (h : Data X T j) :
    ∃ k l : I, k ≠ j ∧ l ≠ j ∧ D X T j k ⬝ᵥ D X T j l = 0 := by
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨l,hl,z⟩ := missing _ j (h.norm hk)
  refine ⟨k,l,hk,hl,?_⟩
  rw [dotProduct_comm,h.inner_product l hk,z,mul_zero]

theorem Data.partition (h : Data X T j) (hk : k ≠ j) (hl : l ≠ j)
    (pq : D X T j k ⬝ᵥ D X T j l = 0) :
    let p := D X T j k
    let q := D X T j l
    ∀ i, i ≠ j → (PM (p i) ∧ q i = 0) ∨ (p i = 0 ∧ PM (q i)) := by
  let p := D X T j k
  let q := D X T j l
  let f (i : I) := (if i=j then (0:ℤ) else 1) - (p i * p i + q i * q i)
  have n (i : I) : 0 ≤ f i := by
    unfold f p q
    by_cases hi : i=j
    · subst i
      rw [ite_eq_left rfl,at_special _ _ hk,at_special _ _ hl]
      decide
    · rw [ite_eq_right hi,sub_nonneg]
      exact budget (h.norm hk) (h.norm hl) (h.norm hi) pq
        (h.inner_product i hk) (h.inner_product i hl)
  have z : ∑ i, f i = 0 := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_add_distrib,off_count]
    change 28 - (p ⬝ᵥ p + q ⬝ᵥ q) = 0
    rw [show p ⬝ᵥ p = 14 from h.norm hk,show q ⬝ᵥ q = 14 from h.norm hl]
    decide
  change ∀ i, i ≠ j → (PM (p i) ∧ q i = 0) ∨ (p i = 0 ∧ PM (q i))
  intro i hi
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => n u)).mp z i (Finset.mem_univ _)
  unfold f at e
  rw [ite_eq_right hi,sub_eq_zero] at e
  exact split_unit e.symm

end Panel26.Complement
