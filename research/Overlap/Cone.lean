import Overlap.Main
import Panel26.Result

/-!
# A graph forced by shifted rank at most three

Fix a class of 23 equal shifted columns and retain the outside
indices with common inner product 1 against the class. Two different
4×4 minors give a bipartition into independent sets. Each part has
at most two elements at the determinant threshold.
-/
namespace Overlap.Cone
open Exact Matrix Fibre
abbrev I := Fin 29
abbrev Set29 := SetN 29
abbrev A (X : Sq 29) := shift (gram X) 28

structure Large (X : Sq 29) (P : Set29) (o : I) : Prop where
  s : Signs X
  n : Normal X
  high : 1188957517256767569920 ≤ X.det.natAbs
  same : Class (gram X) 28 P
  size : P.card = 23
  anchor : o ∈ P

variable {X : Sq 29} {P : Set29} {o i j : I}

theorem sym (X : Sq 29) (i j : I) : A X j i = A X i j := by
  have e : (gram X)ᵀ = gram X := by simp [gram]
  have q : gram X j i = gram X i j := congrArg (fun M : Sq 29 => M i j) e
  simp only [A,shift,Matrix.of_apply,q,eq_comm]

theorem actual (X : Sq 29) {i j : I} (ne : i ≠ j) : gram X i j = A X i j := by
  simp [A,shift,ne]

def Good (X : Sq 29) (o : I) (U : Set29) := ∀ i ∈ U, A X o i = 1

variable (t : Large X P o)
include t

theorem self (i : I) : A X i i = 1 := by
  norm_num [A,shift,gram_diag t.s]

theorem together {i j : I} (hi : i ∈ P) (hj : j ∈ P) :
    A X i j = 1 := (t.same j hj i hi i).trans (self t i)

theorem at_anchor (i : I) {j : I} (hj : j ∈ P) :
    A X i j = A X o i := (t.same j hj o t.anchor i).trans (sym X o i)

theorem flat : Flat.Plain (gram X) P 1 :=
  fun _ hi _ hj ne => (actual X ne).trans (together t hi hj)

theorem independent {U : Set29} (out : Disjoint P U) (good : Good X o U)
    (plain : ∀ i ∈ U, ∀ j ∈ U, A X i j = 1) : U.card ≤ 2 := by
  have pl : DoublePanel.Panel X (P ∪ U) := by
    intro i hi j hj ne
    rw [actual X ne]
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · rw [together t hi hj,abs_one]
    · rw [sym X j i,at_anchor t j hi,good j hj,abs_one]
    · rw [at_anchor t i hj,good i hi,abs_one]
    rw [plain i hi j hj,abs_one]
  have u := Panel26.at_most t.s t.high (Or.inl pl)
  rw [Finset.card_union_of_disjoint out,t.size] at u
  omega

theorem edge {U : Set29} (out : Disjoint P U) (good : Good X o U) (big : 3 ≤ U.card) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ A X i j ≠ 1 := by
  by_contra! h
  apply (show ¬ U.card ≤ 2 by omega)
  apply independent t out good
  intro i hi j hj
  by_cases ne : i = j
  · subst i; exact self t _
  exact h i hi j hj ne

omit t in
private theorem formula (z p q u v r : ℤ) :
    (!![1,1,1,1;1,z,p,q;1,u,1,r;1,v,r,1] : Sq 4).det =
      ((p-1)*(v-1)+(q-1)*(u-1)-(z-1)*(r-1))*(r-1) := by
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [Fin.succAbove,Fin.succ]
  ring

set_option maxHeartbeats 1300000 in
theorem minor (rank : (rat (A X)).rank ≤ 3) {a b i j : I}
    (ao : A X o a = 1) (bo : A X o b = 1) (io : A X o i = 1) (jo : A X o j = 1) :
    ((A X a i-1)*(A X j b-1)+(A X a j-1)*(A X i b-1)-
      (A X a b-1)*(A X i j-1))*(A X i j-1) = 0 := by
  let u : Fin 4 → I := ![o,a,i,j]
  let v : Fin 4 → I := ![o,b,i,j]
  have zero : ((rat (A X)).submatrix u v).det = 0 := by
    by_contra nz
    have d := (rat (A X)).rank_submatrix_le u v
    rw [rank_of_det_ne_zero nz,Fintype.card_fin] at d
    omega
  rw [← cast_minor,Int.cast_eq_zero] at zero
  have e : (A X).submatrix u v =
      !![1,1,1,1;1,A X a b,A X a i,A X a j;
        1,A X i b,1,A X i j;1,A X j b,A X i j,1] := by
    ext r c
    fin_cases r <;> fin_cases c
    · exact self t _
    · exact bo
    · exact io
    · exact jo
    · exact (sym X o a).trans ao
    · rfl
    · rfl
    · rfl
    · exact (sym X o i).trans io
    · rfl
    · exact self t _
    · rfl
    · exact (sym X o j).trans jo
    · rfl
    · exact sym X i j
    · exact self t _
  rw [e,formula] at zero
  exact zero

theorem sparse (rank : (rat (A X)).rank ≤ 3)
    {U : Set29} (out : Disjoint P U) (good : Good X o U) : U.card ≤ 4 := by
  by_contra! large
  obtain ⟨a,ha,b,hb,_,nz⟩ := edge t out good (show 3 ≤ U.card by omega)
  have bound (p : I → Prop) [DecidablePred p]
      (h : ∀ i ∈ U, p i → ∀ j ∈ U, p j → A X i j = 1) :
      (U.filter p).card ≤ 2 := by
    apply independent t (out.mono_right (Finset.filter_subset p U))
    · exact fun i hi => good i (Finset.mem_filter.mp hi).1
    intro i hi j hj
    exact h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
      j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have left := bound (fun i => A X a i = 1) (by
    intro i hi pi j hj pj
    have m := minor t rank (good a ha) (good b hb) (good i hi) (good j hj)
    rw [pi,pj] at m
    by_contra ne
    simp [sub_eq_zero,mul_eq_zero,nz,ne] at m)
  have right := bound (fun i => ¬ A X a i = 1) (by
    intro i hi pi j hj pj
    have m := minor t rank (good a ha) (good a ha) (good i hi) (good j hj)
    rw [self t a,sym X a i,sym X a j] at m
    by_contra ne
    have e : 2*(A X a i-1)*(A X a j-1)*(A X i j-1) = 0 := by
      linear_combination m
    simp [sub_eq_zero,mul_eq_zero,pi,pj,ne] at e)
  have c := Finset.card_filter_add_card_filter_not (s:=U) (fun i => A X a i = 1)
  rw [← c] at large
  exact (Nat.not_lt_of_ge (Nat.add_le_add left right)) large

end Overlap.Cone
