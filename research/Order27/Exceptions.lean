import Order27.Correction
import Order27.Integral

/-! # Exceptional-pair bounds, including the positive-seven refinement

Unordered pairs are represented by their unique increasing orientation.
The iteration keeps the vertex set fixed. No disjointness condition is used.
-/
namespace Order27
open Matrix

variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : Mat ι} {e f : ι × ι}

def exceptional (G : Mat ι) : Finset (ι × ι) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ (G e.1 e.2 = -5 ∨ G e.1 e.2 = 7))

theorem exceptional_iff : e ∈ exceptional G ↔
    e.1 < e.2 ∧ (G e.1 e.2 = -5 ∨ G e.1 e.2 = 7) := by
  simp [exceptional]

theorem count_edit (G : Mat ι) (he : e ∈ exceptional G) (w : ℚ) :
    (exceptional G).card ≤ (exceptional (edit G e.1 e.2 w)).card + 1 := by
  have orient := (exceptional_iff.mp he).1
  have sub : (exceptional G).erase e ⊆ exceptional (edit G e.1 e.2 w) := by
    intro f hf
    obtain ⟨diff,val⟩ := Finset.mem_erase.mp hf
    obtain ⟨lt,edge⟩ := exceptional_iff.mp val
    apply exceptional_iff.mpr
    have eq : edit G e.1 e.2 w f.1 f.2 = G f.1 f.2 := by
      apply edit_other
      · exact fun t => diff (Prod.ext t.1 t.2)
      · rintro ⟨a,b⟩
        rw [a,b] at lt
        exact lt.not_ge orient.le
    rw [eq]
    exact ⟨lt,edge⟩
  exact (Finset.card_erase_add_one he).symm.trans_le
    (Nat.add_le_add_right (Finset.card_le_card sub) 1)

theorem High.correct (h : High G) (he : e ∈ exceptional G) :
    ∃ H : Mat ι, High H ∧ step5 (level G) ≤ level H ∧
      (exceptional G).card ≤ (exceptional H).card + 1 := by
  obtain ⟨lt,eq|eq⟩ := exceptional_iff.mp he
  · obtain ⟨p,up⟩ := h.fix5 lt.ne eq
    exact ⟨_,p,up,count_edit G he _⟩
  · obtain ⟨p,up⟩ := h.fix7 lt.ne eq
    exact ⟨_,p,(step5_le_step7 h.large).trans up,count_edit G he _⟩

theorem High.one (h : High G) (count : 1 ≤ (exceptional G).card) : step5 (level G) ≤ top := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp count
  obtain ⟨_,p,up,_⟩ := h.correct he
  exact up.trans p.upper

theorem High.two (h : High G) (count : 2 ≤ (exceptional G).card) :
    step5 (step5 (level G)) ≤ top := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (exceptional G).card)
  obtain ⟨_,p,up,left⟩ := h.correct he
  exact (step5_mono up).trans (p.one (by omega))

theorem High.few (h : High G) : (exceptional G).card ≤ 2 := by
  by_contra! count
  obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < (exceptional G).card)
  obtain ⟨_,p,up,left⟩ := h.correct he
  have next := (step5_mono h.large).trans up
  exact triple_excess.not_ge ((step5_mono (step5_mono next)).trans (p.two (by omega)))

/-- If there is a seven, it is the only exceptional unordered pair. -/
theorem High.seven_alone (h : High G) {i j : ι} (ij : i < j) (eq : G i j = 7) :
    exceptional G = {(i,j)} := by
  have mem : (i,j) ∈ exceptional G := exceptional_iff.mpr ⟨ij,Or.inr eq⟩
  have bound : (exceptional G).card ≤ 1 := by
    by_contra! count
    obtain ⟨p,up⟩ := h.fix7 ij.ne eq
    have left := count_edit G mem 3
    have atleast : 1 ≤ (exceptional (edit G i j 3)).card := by
      change (exceptional G).card ≤ (exceptional (edit G i j 3)).card + 1 at left
      omega
    exact mixed_excess.not_ge
      ((step5_mono ((step7_mono h.large).trans up)).trans (p.one atleast))
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr mem)
    (by simpa using bound)).symm

/-- Matrix-level form of Proposition 2.2 and its strengthening.
No square determinant or factorization hypothesis is present. -/
theorem exceptional_pairs (r : Relax 27 G) (size : Fintype.card ι = 27)
    (large : (4:ℚ)^26 * R^2 ≤ G.det) :
    (∀ i j, i ≠ j → G i j = -5 ∨ G i j = -1 ∨ G i j = 3 ∨ G i j = 7) ∧
    (exceptional G).card ≤ 2 ∧
    (∀ i j, i < j → G i j = 7 → exceptional G = {(i,j)}) := by
  have h : High G := ⟨r,size,level_low_iff.mpr large⟩
  exact ⟨fun _ _ => h.entries,h.few,fun _ _ => h.seven_alone⟩

variable {A : Exact.Sq 27} {k : ℕ}

theorem candidate_high (c : Exact.Candidate A (2^26*k)) (hk : 198087192576 ≤ k) :
    High (liftQ A) := by
  refine ⟨candidate_relax c,Fintype.card_fin _,level_low_iff.mpr ?_⟩
  rw [candidate_det c,R]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) _) (by positivity)

theorem candidate_exceptions (c : Exact.Candidate A (2^26*k)) (hk : 198087192576 ≤ k) :
    (∀ i j, i ≠ j → A i j = -5 ∨ A i j = -1 ∨ A i j = 3 ∨ A i j = 7) ∧
    (exceptional (liftQ A)).card ≤ 2 ∧
    (∀ i j, i < j → A i j = 7 → exceptional (liftQ A) = {(i,j)}) := by
  have h := candidate_high c hk
  refine ⟨?_,h.few,?_⟩
  · intro i j ij
    have e := h.entries ij
    rw [liftQ_apply] at e
    exact_mod_cast e
  · intro i j ij e
    exact h.seven_alone ij (by simp [e])

/-- Explicit pruning thresholds for one or two exceptional edges. -/
theorem candidate_tiers (c : Exact.Candidate A (2^26*k)) (hk : 198087192576 ≤ k) :
    (1 ≤ (exceptional (liftQ A)).card → k ≤ 202149174131) ∧
    (2 ≤ (exceptional (liftQ A)).card → k ≤ 199897400695) ∧
    (∀ i j, i ≠ j → A i j = 7 → k ≤ 200329286719) := by
  have h := candidate_high c hk
  refine ⟨fun count => ?_,fun count => ?_,fun i j ij eq => ?_⟩
  · have bound := h.one count
    rw [level,candidate_det c] at bound
    by_contra! big
    have lo : (202149174132:ℚ)^2 ≤ (k:ℚ)^2 := by
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt big) _
    norm_num [step5,advance,V,top] at lo bound
    linarith only [lo,bound]
  · have bound := h.two count
    rw [level,candidate_det c] at bound
    by_contra! big
    have lo : (199897400696:ℚ)^2 ≤ (k:ℚ)^2 := by
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt big) _
    norm_num [step5,advance,V,top] at lo bound
    linarith only [lo,bound]
  · obtain ⟨p,up⟩ := h.fix7 ij (by simp [eq])
    have bound := up.trans p.upper
    rw [level,candidate_det c] at bound
    by_contra! big
    have lo : (200329286720:ℚ)^2 ≤ (k:ℚ)^2 := by
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt big) _
    norm_num [step7,advance,V,top] at lo bound
    linarith only [lo,bound]

end Order27
