import Archive29.Census.Support

/-!
# Matching the ten special rows with the ten special columns

On B, C and D, each row is missing exactly one positive in its
own block. The reverse assertion follows by transposition.
-/

namespace Types29.Census
open Exact Matrix Finset

def Special (a : J) : Prop := a ≠ 0 ∧ a ≠ 4
instance (a : J) : Decidable (Special a) := by unfold Special;infer_instance

def Mate (X : Sq 29) (f g : I → J) (i j : I) : Prop :=
  Special (f i) ∧ g j = f i ∧ X i j = -1

variable {X : Sq 29} {f g : I → J} {i j k l : I}

theorem Mate.flip (m : Mate X f g i j) : Mate Xᵀ g f j i :=
  ⟨by rw [m.2.1];exact m.1,m.2.1.symm,m.2.2⟩

theorem mate (h : SolomonFrame X f g) (hi : Special (f i)) :
    ∃! j, Mate X f g i j := by
  have all : ∀ a : J, Special a → (s320 a).toNat - hits a a = 1 := by decide +kernel
  let S := members g (f i)
  let N := S \ (pos X i ∩ S)
  have card : N.card = 1 := by
    rw [show N = S \ (pos X i ∩ S) by rfl,card_sdiff_of_subset (inter_subset_right)]
    rw [show S = members g (f i) by rfl,card_members (frame_transpose h),incidence h]
    exact all _ hi
  have mem (j : I) : j ∈ N ↔ Mate X f g i j := by
    simp only [N,S,Finset.mem_sdiff,Finset.mem_inter,members_iff,mem_pos,Mate,hi,true_and]
    rcases h.rows.signs i j with v|v <;> simp [v]
  obtain ⟨j,eq⟩ := card_eq_one.mp card
  refine ⟨j,(mem j).mp (by simp [eq]),?_⟩
  intro k mk
  have t := (mem k).mpr mk
  simpa only [eq,Finset.mem_singleton] using t

theorem Mate.unique (h : SolomonFrame X f g) (u : Mate X f g i j)
    (v : Mate X f g i k) : j = k :=
  (mate h u.1).unique u v

theorem Mate.other (h : SolomonFrame X f g) (u : Mate X f g i j)
    (v : Mate X f g k l) (ne : i ≠ k) : j ≠ l := by
  rintro rfl
  exact ne (u.flip.unique (frame_transpose h) v.flip)

theorem no_positive (h : SolomonFrame X f g) (i j : I)
    (e : hits (f i) (g j) = 0) : X i j ≠ 1 := by
  intro v
  have p : j ∈ pos X i ∩ members g (g j) :=
    Finset.mem_inter.mpr ⟨(mem_pos _ _ _).mpr v,(members_iff _ _ _).mpr rfl⟩
  have q := Finset.card_pos.mpr ⟨j,p⟩
  rw [incidence h,e] at q
  exact (Nat.lt_irrefl _ q)

theorem all_positive (h : SolomonFrame X f g) (i j : I)
    (e : hits (f i) (g j) = (s320 (g j)).toNat) : X i j = 1 := by
  have eq : pos X i ∩ members g (g j) = members g (g j) := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    rw [incidence h,e,card_members (frame_transpose h)]
  have p : j ∈ pos X i ∩ members g (g j) := by
    rw [eq]
    exact (members_iff _ _ _).mpr rfl
  exact (mem_pos _ _ _).mp (Finset.mem_inter.mp p).1

theorem positive_E (h : SolomonFrame X f g) (hj : g j = 4) :
    X i j = 1 ↔ f i ≠ 0 := by
  have a : ∀ k : J, k ≠ 0 → hits k 4 = (s320 4).toNat := by decide +kernel
  constructor
  · intro p k
    exact no_positive h i j (by rw [k,hj];rfl) p
  · intro hi
    exact all_positive h i j (by rw [hj];exact a _ hi)

theorem Mate.boundary (m : Mate X f g i j) (h : SolomonFrame X f g) (hk : g k ≠ 0) :
    X i k = 1 ↔ g k = 4 ∨ (g k = f i ∧ k ≠ j) := by
  have z : ∀ x : J × J, Special x.1 → x.2 ≠ 0 → x.2 ≠ 4 → x.2 ≠ x.1 → hits x.1 x.2 = 0 :=
    by decide +kernel
  constructor
  · intro p
    by_cases ke : g k = 4
    · exact Or.inl ke
    right
    refine ⟨?_,?_⟩
    · by_contra ne
      exact no_positive h i k (z (f i,g k) m.1 hk ke ne) p
    · intro v
      subst k
      rw [m.2.2] at p
      contradiction
  · rintro (e|⟨e,n⟩)
    · exact (positive_E h e).mpr m.1.1
    rcases h.rows.signs i k with p|p
    · exact p
    exact (n (Mate.unique h ⟨m.1,e,p⟩ m)).elim

#print axioms mate
#print axioms Mate.boundary

end Types29.Census
