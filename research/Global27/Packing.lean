import Global27.Shape
import Global27.Shapes

/-! # Necessary packing conditions on a strict improvement -/
namespace Global27.Hull
open Order27 Exact.Blocks

theorem take_bound {x : ℕ} {L : List ℕ} (ok : fits x L = true) (k : ℕ) :
    (L.take k).sum ≤ ((x::L).take k).sum := by
  induction k generalizing x L with
  | zero => simp
  | succ k ih =>
    rw [List.take_succ_cons,List.sum_cons]
    cases L with
    | nil => simp
    | cons a L =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [List.take_succ_cons,List.sum_cons]
      exact Nat.add_le_add ok.1.2 (ih ok.2)

variable {ι β : Type} [Fintype ι] [DecidableEq β]
    {u : ι → β} {B : List β} {S : Finset ι} {k r : ℕ} {L : List ℕ}

theorem mass (ok : fits r (B.map (fibre u)) = true) (mem : ∀ i ∈ S, u i ∈ B)
    (few : (S.image u).card ≤ k) : S.card ≤ ((B.map (fibre u)).take k).sum := by
  induction B generalizing r S k with
  | nil =>
    have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => List.not_mem_nil (mem i hi))
    simp [h]
  | cons b B ih =>
    simp only [List.map_cons,fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases used : b ∈ S.image u
    · let T := S.filter fun i => u i ≠ b
      have sub : T.image u ⊂ S.image u := by
        refine ⟨Finset.image_subset_image (Finset.filter_subset _ _),?_⟩
        intro h
        obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (h used)
        exact (Finset.mem_filter.mp hi).2 e
      have m : ∀ i ∈ T, u i ∈ B := fun i h =>
        (List.mem_cons.mp (mem _ (Finset.mem_filter.mp h).1)).resolve_left (Finset.mem_filter.mp h).2
      have le := Finset.card_lt_card sub
      have head : (S.filter fun i => u i = b).card ≤ fibre u b := by
        rw [fibre,Fintype.card_subtype]
        exact Finset.card_le_card (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
      cases k with
      | zero => omega
      | succ k =>
        rw [List.map_cons,List.take_succ_cons,List.sum_cons,←Finset.card_filter_add_card_filter_not
          (s:=S) (fun i => u i=b)]
        exact Nat.add_le_add head (ih ok.2 m (show (T.image u).card ≤ k by omega))
    have m : ∀ i ∈ S, u i ∈ B := fun i hi =>
      (List.mem_cons.mp (mem i hi)).resolve_left
        (fun e => used (Finset.mem_image.mpr ⟨i,hi,e⟩))
    rw [List.map_cons]
    exact (ih ok.2 m few).trans (take_bound ok.2 k)

theorem Shape.top (s : Shape u B L) (ok : fits r L = true) (few : (S.image u).card ≤ k) :
    S.card ≤ (L.take k).sum := by
  rw [←s.sizes] at ok ⊢
  exact mass ok (fun i _ => s.complete i) few

variable [DecidableEq ι] {G : Mat ι} {f : ι → ι}

omit [Fintype ι] in
theorem reduce_colours (same : ∀ i j, u i=u j → f i=f j) (S : Finset ι) :
    (S.image f).card ≤ (S.image u).card := by
  classical
  rcases isEmpty_or_nonempty ι with h|h
  · have e : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i => isEmptyElim i)
    simp [e]
  let g := fun b => f (Function.invFun u b)
  apply Finset.card_le_card_of_surjOn g
  intro b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨u i,Finset.mem_image_of_mem _ hi,same _ _ Function.apply_invFun_apply⟩

def Above (G : Mat ι) : Prop := (4:ℚ)^26 * R^2 < G.det

theorem partition (p : High (pull G f)) (r : Free G f) (big : Above (pull G f)) :
    ∃ L ∈ shapes, fits 27 L = true ∧ L.sum = 27 ∧ ∃ B, Shape f B L := by
  obtain ⟨L,B,v,t,s,e⟩ := shape p r
  rw [Above,e] at big
  have w := lt_of_mul_lt_mul_left big (by positivity)
  have high : target < weight 1 0 L := by
    unfold R at w
    unfold target
    exact_mod_cast w
  exact ⟨L,member v t high,v,t,B,s⟩

theorem packing (p : High G) (big : Above G) (c : Cliques G u) :
    ∃ L ∈ shapes, fits 27 L = true ∧ L.sum = 27 ∧
      ∀ S : Finset ι, ∀ k, (S.image u).card ≤ k → S.card ≤ (L.take k).sum := by
  obtain ⟨f,h,e,le,m⟩ := coloured p c
  obtain ⟨L,q,v,t,_,s⟩ := partition h e (lt_of_lt_of_le big le)
  exact ⟨L,q,v,t,fun S _ few => s.top v ((reduce_colours m S).trans few)⟩

theorem pack_limits (p : High G) (big : Above G) (c : Cliques G u) (S : Finset ι) :
    ((S.image u).card ≤ 1 → S.card ≤ 11) ∧
    ((S.image u).card ≤ 2 → S.card ≤ 17) ∧
    ((S.image u).card ≤ 3 → S.card ≤ 22) ∧
    ((S.image u).card ≤ 4 → S.card ≤ 26) := by
  obtain ⟨L,q,_,_,m⟩ := packing p big c
  obtain ⟨_,_,a,b,d,e⟩ := sizes q
  exact ⟨fun h => (m _ _ h).trans a,fun h => (m _ _ h).trans b,
    fun h => (m _ _ h).trans d,fun h => (m _ _ h).trans e⟩

end Global27.Hull
