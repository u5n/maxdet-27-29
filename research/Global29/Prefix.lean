import Global29.Projection

/-!
# Conditions on an incomplete principal submatrix

Let R be the indices already exposed and P its complement. A coordinate
of R is pinned if the corresponding unit vector is in the row span of
the shifted principal submatrix. Choose T in the opposite shifted Gram with size
equal to the largest original class. On centering over T, the rows in P span every
pinned row. A basis W among P controls this rank, and agreement on the
other new coordinates P ∖ W suffices to preserve every old twin pair.

No determinant or threshold hypothesis occurs in the structural bounds.
-/

namespace Global29
open Exact Matrix Overlap Fibre

abbrev Point := I → ℚ
def A (X : Sq 29) := rat (shift (gram X) 28)

def Pinned (B : Q 29) (R : FSet) (i : I) : Prop :=
  ∃ z : I → ℚ, ∀ k ∈ R, ∑ u ∈ R, z u * B u k = if i=k then 1 else 0

def TwinsOn (B : Q 29) (R F : FSet) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ R, B i k = B j k

def rowSpan (D : Q 29) (W : FSet) : Submodule ℚ Point :=
  Submodule.span ℚ (D.row '' (W : Set I))

variable {X : Sq 29} {U T R P W F J : FSet} {i j : I}
    {B D : Q 29}

theorem annihilator (ht : Class (gram Xᵀ) 28 T) : A X * centeredRows X T = 0 := by
  have h : center T * delta (rat X)ᵀ 28 = 0 := killed ht
  have e := congrArg Matrix.transpose h
  rw [transpose_mul,(center_proj T).symm,transpose_zero] at e
  have sym : (delta (rat X)ᵀ 28)ᵀ = delta (rat X)ᵀ 28 := by
    simp [delta]
  rw [sym] at e
  have ax : delta (rat X) 28 * rat X = rat X * delta (rat X)ᵀ 28 := by
    simp only [delta,transpose_transpose,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  have z : A X = delta (rat X) 28 := by simpa only [A,Int.cast_ofNat] using (delta_rat X 28).symm
  rw [z,centeredRows,← Matrix.mul_assoc,ax,Matrix.mul_assoc,e,Matrix.mul_zero]

theorem select (D : Q 29) (P : FSet) :
    ∃ W ⊆ P, LinearIndepOn ℚ D.row (W : Set I) ∧
      ∀ i ∈ P, D.row i ∈ rowSpan D W := by
  classical
  obtain ⟨b,sub,_,sp,li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ D.row) (Set.empty_subset (P : Set I))
  refine ⟨b.toFinset,fun _ h => sub (Set.mem_toFinset.mp h),?_,?_⟩
  · simpa using li
  intro i h
  rw [rowSpan,Set.coe_toFinset]
  exact sp ⟨i,h,rfl⟩

theorem relation (eq : B * D = 0) (i : I) :
    ∑ k, B i k • D.row k = 0 := by
  funext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply,
    Matrix.mul_apply,Pi.zero_apply,Matrix.zero_apply] using
    congrArg (fun M : Q 29 => M i j) eq

theorem restrict_relation (eq : B * D = 0) (R : FSet) (i : I) :
    (∑ k ∈ R, B i k • D.row k) + ∑ k ∈ Rᶜ, B i k • D.row k = 0 :=
  (Finset.sum_add_sum_compl R _).trans (relation eq _)

theorem pinned_span (eq : B * D = 0)
    (sp : ∀ k ∈ Rᶜ, D.row k ∈ rowSpan D W)
    (hi : i ∈ R) (pin : Pinned B R i) : D.row i ∈ rowSpan D W := by
  obtain ⟨z,hz⟩ := pin
  have e (u : I) : (∑ k ∈ R, B u k • D.row k) ∈ rowSpan D W := by
    rw [eq_neg_of_add_eq_zero_left (restrict_relation eq R u)]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (sp k hk))
  have item := (rowSpan D W).sum_mem (t:=R) (fun u _ =>
    (rowSpan D W).smul_mem (z u) (e u))
  simp only [Finset.smul_sum,smul_smul] at item
  rw [Finset.sum_comm] at item
  have val (k : I) (hk : k ∈ R) :
      ∑ u ∈ R, (z u * B u k) • D.row k = if i=k then D.row k else 0 := by
    rw [← Finset.sum_smul,hz k hk]
    split <;> simp
  simpa only [Finset.sum_congr rfl val,Finset.sum_ite_eq,hi,↓reduceIte] using item

theorem rank_limit (eq : B * D = 0)
    (li : LinearIndepOn ℚ D.row (W : Set I))
    (sp : ∀ k ∈ Rᶜ, D.row k ∈ rowSpan D W)
    (sub : U ⊆ R) (pin : ∀ i ∈ U, Pinned B R i) :
    (mask (U ∪ Rᶜ) * D).rank ≤ W.card := by
  have dim : Module.finrank ℚ (rowSpan D W) = W.card := by
    rw [rowSpan,Set.image_eq_range,finrank_span_eq_card li]
    exact Fintype.card_coe W
  rw [rank_eq_finrank_span_row,← dim]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ U ∪ Rᶜ
  · have row : (mask (U ∪ Rᶜ) * D).row i = D.row i := by
      funext j
      rw [Matrix.row_apply,mask_mul,ite_eq_left hi]
      rfl
    rw [row]
    rcases Finset.mem_union.mp hi with h|h
    · exact pinned_span eq sp (sub h) (pin i h)
    exact sp i h
  have row : (mask (U ∪ Rᶜ) * D).row i = 0 := by
    funext j
    rw [Matrix.row_apply,mask_mul,ite_eq_right hi]
    rfl
  rw [row]
  exact Submodule.zero_mem _

theorem identify (eq : B * D = 0)
    (li : LinearIndepOn ℚ D.row (W : Set I))
    (hi : ∀ k ∈ R, B i k = B j k) (hj : ∀ k ∈ Rᶜ \ W, B i k = B j k) :
    B.row i = B.row j := by
  have z : ∑ k, (B i k - B j k) • D.row k = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,relation eq,sub_zero]
  have ew : ∑ k ∈ W, (B i k - B j k) • D.row k = 0 := by
    rw [← z]
    apply Finset.sum_subset (Finset.subset_univ W)
    intro k _ outside
    by_cases h : k ∈ R
    · rw [hi k h,sub_self,zero_smul]
    rw [hj k (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr h,outside⟩),sub_self,zero_smul]
  have e (k : I) (hk : k ∈ W) : B i k = B j k := by
    have li' : LinearIndependent ℚ (fun k : W => D.row k) := li
    have y := Fintype.linearIndependent_iff.mp li' (fun k => B i k - B j k)
      (by rw [← Finset.sum_coe_sort] at ew;exact ew) ⟨k,hk⟩
    exact sub_eq_zero.mp y
  funext k
  by_cases hw : k ∈ W
  · exact e k hw
  by_cases hr : k ∈ R
  · exact hi k hr
  exact hj k (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hr,hw⟩)

theorem twin_pair {i j : I} (h : (A X).row i = (A X).row j) (k : I) :
    shift (gram X) 28 k i = shift (gram X) 28 k j := by
  have sym : (A X)ᵀ = A X := by
    rw [A,← delta_rat]
    simp [delta]
  have s (i : I) : A X k i = A X i k := congrArg (fun B : Q 29 => B i k) sym
  have q : A X k i = A X k j := (s i).trans ((congrFun h k).trans (s j).symm)
  exact_mod_cast (show (shift (gram X) 28 k i:ℚ) = (shift (gram X) 28 k j:ℚ) from q)

structure Cut (X : Sq 29) (R U J T : FSet) : Prop where
  outside : J ⊆ Rᶜ
  cls : Class (gram Xᵀ) 28 T
  matchSize : ∃ M, Class (gram X) 28 M ∧ M.card = T.card
  maximal : ∀ B, Class (gram X) 28 B → B.card ≤ T.card
  rank : (U.card+Rᶜ.card)*T.card ≤ T.card + 28*((Rᶜ \ J).card+1)
  resolve : ∀ i j, (∀ k ∈ R, A X i k = A X j k) →
    (∀ k ∈ J, A X i k = A X j k) → (A X).row i = (A X).row j

theorem prefix_cut (s : Signs X) (sm : Catalogue29.Smaller (gram X) (gram Xᵀ))
    (sub : U ⊆ R) (pin : ∀ i ∈ U, Pinned (A X) R i) :
    ∃ J T, Cut X R U J T := by
  classical
  let S := Finset.univ.filter (fun M : FSet => Class (gram X) 28 M)
  have ne : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Class]⟩⟩
  obtain ⟨M,mem,maximal⟩ := Finset.exists_max_image S Finset.card ne
  have hm := (Finset.mem_filter.mp mem).2
  obtain ⟨Y,y,m⟩ := sm _ hm
  obtain ⟨T,inc,card⟩ := Finset.exists_subset_card_eq m
  have ht : Class (gram Xᵀ) 28 T := fun i hi j hj => y i (inc hi) j (inc hj)
  have top (F : FSet) (h : Class (gram X) 28 F) : F.card ≤ T.card := by
    rw [card]
    exact maximal F (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨W,ws,li,sp⟩ := select (centeredRows X T) Rᶜ
  have eq := annihilator ht
  refine ⟨Rᶜ \ W,T,Finset.sdiff_subset,ht,⟨M,hm,card.symm⟩,top,?_,fun _ _ => identify eq li⟩
  have b := rectangle (U:=U ∪ Rᶜ) s ht
  have disjoint : Disjoint U Rᶜ := Finset.disjoint_left.mpr fun i hi hj =>
    Finset.mem_compl.mp hj (sub hi)
  rw [Finset.card_union_of_disjoint disjoint] at b
  have diff : Rᶜ \ (Rᶜ \ W) = W := by
    ext i
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by by_contra no;exact h.2 ⟨h.1,no⟩,fun h => ⟨ws h,fun k => k.2 h⟩⟩
  rw [diff]
  exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (rank_limit eq li sp sub pin) 1)) _)

theorem Cut.bound (p : Cut X R U J T) (tw : TwinsOn (A X) R F)
    {L : FSet} (lf : L ⊆ F) (same : TwinsOn (A X) J L) : L.card ≤ T.card := by
  apply p.maximal
  intro i hi j hj k
  exact twin_pair (p.resolve i j (tw i (lf hi) j (lf hj)) (same i hi j hj)) k

#check prefix_cut
#print axioms prefix_cut
end Global29
