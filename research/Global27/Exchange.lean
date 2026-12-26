import Global27.Independence

/-!
# Maximal backbone of a strict improvement

A maximum independent set can be chosen in each orientation. Any
independent subset outside this set must meet at least its own number
of anchor positions. In particular the vertices touching just one
position form a clique together with that position. This remains true
in the presence of a single exceptional pair.
-/
namespace Global27.Width
open Exact Matrix
variable {G X : Sq 27} {S T U : Set27} {m : ℕ} {i j : I}

structure Broad (G : Sq 27) (S : Set27) : Prop where
  free : Independent G S
  maximum : ∀ T, Independent G T → T.card ≤ S.card
  lower : 5 ≤ S.card
  upper : S.card ≤ 14

theorem broad (c : Candidate G (2^26*m)) (hk : 198087192576 < m) :
    ∃ S, Broad G S := by
  classical
  obtain ⟨B,hb,ind⟩ := Hull.five_candidate c hk
  let A := (Finset.univ : Set27).powerset.filter (Independent G)
  have mem (V) (h : Independent G V) : V ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h⟩
  obtain ⟨S,l,q⟩ := Finset.exists_max_image A Finset.card ⟨B,mem B ind⟩
  have w := (Finset.mem_filter.mp l).2
  exact ⟨S,w,fun T p => q _ (mem T p),hb ▸ q _ (mem B ind),candidate_bound c hk.le w⟩

theorem Broad.exchange (h : Broad G S) (sym : Gᵀ=G)
    (out : ∀ i ∈ T, i ∉ S) (ind : Independent G T)
    (sub : U ⊆ S) (only : ∀ i ∈ T, ∀ j ∈ S, j ∉ U → G i j= -1) :
    T.card ≤ U.card := by
  have a : Independent G (T ∪ (S \ U)) := by
    intro i hi j hj ne
    rcases Finset.mem_union.mp hi with p|p <;>
      rcases Finset.mem_union.mp hj with q|q
    · exact ind _ p _ q ne
    · exact only _ p _ (Finset.mem_sdiff.mp q).1 (Finset.mem_sdiff.mp q).2
    · rw [show G i j=G j i from congrArg (fun M => M j i) sym]
      exact only _ q _ (Finset.mem_sdiff.mp p).1 (Finset.mem_sdiff.mp p).2
    exact h.free _ (Finset.mem_sdiff.mp p).1 _ (Finset.mem_sdiff.mp q).1 ne
  have le := h.maximum _ a
  have dis : Disjoint T (S \ U) := Finset.disjoint_left.mpr
    (fun i p q => out _ p (Finset.mem_sdiff.mp q).1)
  rw [Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset sub] at le
  have size := Finset.card_le_card sub
  omega

def neighbours (G : Sq 27) (S : Set27) (T : Set27) : Set27 :=
  S.filter (fun j => ∃ i ∈ T, G i j ≠ -1)

theorem Broad.enough (h : Broad G S) (sym : Gᵀ=G)
    (out : ∀ i ∈ T, i ∉ S) (ind : Independent G T) :
    T.card ≤ (neighbours G S T).card := by
  apply h.exchange sym out ind (Finset.filter_subset _ _)
  intro i hi j hj un
  by_contra edge
  exact un (Finset.mem_filter.mpr ⟨hj,i,hi,edge⟩)

theorem Broad.touch (h : Broad G S) (sym : Gᵀ=G) (out : i ∉ S) :
    ∃ j ∈ S, G i j ≠ -1 := by
  by_contra! empty
  have p : Independent G {i} := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb]
    intro ne;contradiction
  have bad := h.exchange sym (by simpa using out) p (Finset.empty_subset S)
    (fun a ha j hj _ => by rw [Finset.mem_singleton.mp ha];exact empty j hj)
  simp at bad

def Attached (G : Sq 27) (S : Set27) (a i : I) :=
  i ∉ S ∧ ∀ j ∈ S, j ≠ a → G i j= -1

theorem Broad.compatible (h : Broad G S) (sym : Gᵀ=G) {a : I} (ha : a ∈ S)
    (x : Attached G S a i) (y : Attached G S a j) (ne : i ≠ j) :
    G i j ≠ -1 := by
  intro bad
  have ind : Independent G {i,j} := by
    intro k hk l hl
    have r : G j i= -1 := (congrArg (fun M => M j i) sym).symm.trans bad
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
    rcases hk with e|e <;> rcases hl with g|g <;> rw [e,g] <;> intro t
    · contradiction
    · exact bad
    · exact r
    contradiction
  have b := h.exchange sym (fun k hk => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact x.1
      exact y.1) ind (Finset.singleton_subset_iff.mpr ha)
    (fun k hk l hl m => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk m
      rcases hk with rfl|rfl
      · exact x.2 l hl m
      exact y.2 l hl m)
  simp [ne] at b

theorem sign_broad (s : Signs X) (n : Normal X)
    (big : 13293406466724593664 < X.det.natAbs) : ∃ S, Broad (gram X) S := by
  obtain ⟨k,hk,eq⟩ := step_above s 198087192576 (by omega)
  have c := candidate s n (fun e => by rw [e] at big;omega)
  rw [eq] at c
  exact broad c hk

theorem two_bases (s : Signs X) (n : Normal X) (big : 13293406466724593664 < X.det.natAbs) :
    (∃ S, Broad (gram X) S) ∧ ∃ S, Broad (gram Xᵀ) S :=
  ⟨sign_broad s n big,sign_broad (trans_sign s) (trans_normal n) (by rw [det_transpose];exact big)⟩

end Global27.Width
