import Panel26.Partition

/-!
# The three-dimensional complement at a full panel column

The two disjoint signed vectors p and q complete the column-deleted
partial Hadamard via p+q and p−q. The last vector is the sum of the
26 original rows minus 54 times the distinguished unit vector.
-/

namespace Panel26
open Exact Matrix Finset
open _root_.Panel26.Complement

variable {X : Sq 29} {T : SetN 29} {i j : I}

def rest (X : Sq 29) (T : SetN 29) (j : I) : Row :=
  fun k => Exact.Panel.col X T k - if k=j then 54 else 0

theorem rest_dot (X : Sq 29) (T : SetN 29) (j : I) (v : Row) :
    rest X T j ⬝ᵥ v = (∑ i ∈ T, X i ⬝ᵥ v) - 54 * v j := by
  simp only [rest,dotProduct,Exact.Panel.col,sub_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem rest_at (h : Data X T j) : rest X T j j = -28 := by
  have e : Exact.Panel.col X T j = 26 := by
    rw [Exact.Panel.col,Finset.sum_congr rfl h.column,Finset.sum_const,h.size]
    decide
  rw [rest,e,ite_eq_left rfl];decide

theorem rest_kernel (h : Data X T j) (hi : i ∈ T) : X i ⬝ᵥ rest X T j = 0 := by
  rw [dotProduct_comm,rest_dot,h.column i hi]
  have d (k : I) (hk : k ∈ T) : X k ⬝ᵥ X i = (if i=k then 28 else 0) + 1 :=
    h.entry hk hi
  rw [Finset.sum_congr rfl d]
  norm_num [Finset.sum_add_distrib,hi,h.size]

theorem rest_norm (h : Data X T j) : rest X T j ⬝ᵥ rest X T j = 1512 := by
  rw [rest_dot,Finset.sum_eq_zero (fun _ => rest_kernel h),rest_at h]
  decide

theorem rest_orthogonal (h : Data X T j) (k : I) (hk : k ≠ j) :
    D X T j k ⬝ᵥ rest X T j = 0 := by
  rw [dotProduct_comm,rest_dot,Finset.sum_eq_zero (fun _ hi => h.kernel k hi),
    at_special _ _ hk]
  decide

theorem full_explicit (s : Signs X) (size : T.card = 26)
    (pl : Exact.Flat.Plain (gram X) T 1) (col : ∀ i ∈ T, X i j = 1) :
    ∃ p q : Row, FullFrame X T j p q (rest X T j) := by
  have h : Data X T j := ⟨s,size,pl,col⟩
  obtain ⟨k,l,hk,hl,pq⟩ := h.pair
  exact ⟨D X T j k,D X T j l,at_special _ _ hk,at_special _ _ hl,h.partition hk hl pq,
    fun _ hi => h.kernel k hi,fun _ hi => h.kernel l hi,fun _ hi => rest_kernel h hi,
    h.norm hk,h.norm hl,rest_norm h,pq,rest_orthogonal h _ hk,
    rest_orthogonal h _ hl,rest_at h⟩

theorem full (s : Signs X) (size : T.card = 26) (pl : Exact.Flat.Plain (gram X) T 1)
    (col : ∀ i ∈ T, X i j = 1) :
    ∃ p q r : Row, FullFrame X T j p q r := by
  obtain ⟨p,q,h⟩ := full_explicit s size pl col
  exact ⟨p,q,rest X T j,h⟩

#print axioms full_explicit
#print axioms full

end Panel26
