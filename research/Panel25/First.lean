import Panel25.Complement

/-!
# Obtaining the first signed missing row

A row of the complement has norm squared 84. Its 28 relevant entries
are odd, so one has magnitude one. Half the difference, with the sign
of this entry, of the corresponding rows has all entries odd off the
distinguished coordinate. Its norm squared is exactly 28.
-/
namespace Panel25
open Exact Finset Panel26
open Matrix hiding col
open Exact.Panel (inner col)

variable {X : Sq 29} {T : SetN 29} {i j k l : I}

private theorem size_others (j : I) :
    ∑ i : I, ((1:ℤ) - if i=j then 1 else 0) = 28 := by
  simp [Finset.sum_sub_distrib]

theorem Full.odd_column (h : Full X T j) (k : I) : 2 ∣ col X T k - 1 := by
  have e : 2 ∣ ∑ i ∈ T, (X i k - 1) := by
    apply Finset.dvd_sum
    intro i _
    rcases h.signs i k with a|a <;> rw [a] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_const,h.size,nsmul_eq_mul] at e
  unfold col
  omega

theorem Full.mod_four (h : Full X T j) (k : I) (hl : l ≠ j) :
    4 ∣ D X T j k l - (1 - col X T k - col X T l) := by
  have d : 4 ∣ ∑ i ∈ T, (1 - X i k - X i l + X i k * X i l) := by
    apply Finset.dvd_sum
    intro i _
    rcases h.signs i k with a|a <;> rcases h.signs i l with b|b <;> rw [a,b] <;> decide
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    h.size,nsmul_eq_mul] at d
  rw [D,ite_eq_right hl,inner,col,col]
  split <;> omega

theorem Full.pair (h : Full X T j) :
    ∃ k l, k ≠ j ∧ l ≠ j ∧ PM (D X T j k l) := by
  obtain ⟨k,hk⟩ := exists_ne j
  by_contra bad
  have big (l : I) : 9 * ((1:ℤ) - if l=j then 1 else 0) ≤
      D X T j k l * D X T j k l := by
    by_cases eq : l=j
    · subst l;simp [at_special _ _ hk]
    have t := h.mod_four k eq
    have a := h.odd_column k
    have b := h.odd_column l
    have ne : ¬ PM (D X T j k l) := fun v => bad ⟨k,l,hk,eq,v⟩
    unfold PM at ne
    rw [ite_eq_right eq]
    rcases show D X T j k l ≤ -3 ∨ 3 ≤ D X T j k l by omega with m|m <;>
      nlinarith only [m]
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => big l)
  rw [← Finset.mul_sum,size_others,← dotProduct,h.norm hk] at e
  omega

private theorem min_signs (p : Row) (j : I) (z : p j = 0)
    (odd : ∀ i, i ≠ j → 2 ∣ p i - 1) (n : p ⬝ᵥ p = 28) :
    ∀ i, i ≠ j → PM (p i) := by
  have nonneg (i : I) : 0 ≤ p i * p i - (1 - if i=j then 1 else 0) := by
    by_cases hi : i=j
    · simp [hi,z]
    rw [ite_eq_right hi]
    have q := odd i hi
    rcases show p i ≤ -1 ∨ 1 ≤ p i by omega with t|t <;> nlinarith only [t]
  have e : ∑ i, (p i * p i - (1 - if i=j then 1 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib,← dotProduct,size_others,n,sub_self]
  intro i hi
  have c := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp e i
    (Finset.mem_univ _)
  rw [ite_eq_right hi] at c
  have t : (p i-1)*(p i+1) = 0 := by linarith only [c]
  rcases mul_eq_zero.mp t with d|d
  · exact .inl (by omega)
  exact .inr (by omega)

theorem Full.first (h : Full X T j) :
    ∃ p : Row, (∀ i, i ≠ j → PM (p i)) ∧ p j = 0 ∧
      (∀ i ∈ T, X i ⬝ᵥ p = 0) ∧ p ⬝ᵥ p = 28 := by
  obtain ⟨k,l,hk,hl,e⟩ := h.pair
  let d := D X T j k l
  let p : Row := fun i => (D X T j k i - d * D X T j l i) / 2
  have z : p j = 0 := by
    simp [p,at_special _ _ hk,at_special _ _ hl]
  have q (i : I) (hi : i ≠ j) :
      4 ∣ D X T j k i - d * D X T j l i - 2 := by
    have a := h.mod_four k hi
    have b := h.mod_four l hi
    have c := h.mod_four k hl
    have o := h.odd_column i
    have u := h.odd_column k
    unfold d
    rcases e with f|f <;> rw [f] <;> omega
  have rep : (2:ℤ) • p = D X T j k - d • D X T j l := by
    funext i
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    by_cases hi : i=j
    · subst i;rw [z,at_special _ _ hk,at_special _ _ hl];ring
    have a := q i hi
    unfold p
    omega
  have n : p ⬝ᵥ p = 28 := by
    have first := congrArg (fun v : Row => v ⬝ᵥ v) rep
    have t : D X T j k ⬝ᵥ D X T j l = 28*d := by
      rw [dotProduct_comm,h.inner_product l hk]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,h.norm hk,h.norm hl,dotProduct_comm (D X T j l) (D X T j k),t] at first
    change PM d at e
    rcases e with a|a <;> rw [a] at first <;> linarith only [first]
  refine ⟨p,min_signs p j z ?_ n,z,?_,n⟩
  · intro i hi
    have a := q i hi
    unfold p
    omega
  intro i hi
  have t := congrArg (fun v : Row => X i ⬝ᵥ v) rep
  simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul,h.kernel _ hi] at t
  omega

#print axioms Full.first

end Panel25
