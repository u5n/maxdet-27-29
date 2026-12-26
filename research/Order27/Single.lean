import Order27.OneException

/-! # Bounds for the relaxation with one prescribed exceptional entry -/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary)
variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : Mat ι} {i j : ι}

theorem peak_one_lt (p : High G) (ij : i < j) (e : Unusual G i j) :
    ∃ (L : List ℕ) (x y : Fin L.sum → ℚ), Core L ∧ L.sum = 25 ∧
      Ordinary x ∧ Ordinary y ∧ High (pair (model 6 L) x y 27 (G i j)) ∧
      G.det ≤ (pair (model 6 L) x y 27 (G i j)).det := by
  have a : (i,j) ∈ exceptional G := exceptional_iff.mpr ⟨ij,e⟩
  have eq := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr a)
    (by rw [Finset.card_singleton]; exact p.at_most_one)
  have h : Confined G i j i j := confined_of_list p (by rw [Finset.insert_eq_of_mem
    (Finset.mem_singleton_self _),eq])
  let u : Fin 2 ↪ ι := ⟨![i,j],by
    intro a b eq
    fin_cases a <;> fin_cases b
    · rfl
    · exact (ij.ne eq).elim
    · exact (ij.ne eq.symm).elim
    · rfl⟩
  have clean : Clean u G := h.clean p (fun x =>
    ⟨x.property 0,x.property 1,x.property 0,x.property 1⟩)
  obtain ⟨L,X,c,size,ordinary,high,bound⟩ := canonical_corner p clean
  rw [Fintype.card_fin] at size
  have f : G.submatrix u u = corner 27 (G i j) 27 := by
    ext k l
    fin_cases k <;> fin_cases l
    · exact p.diag i
    · rfl
    · exact mirror p.pd j i
    · exact p.diag j
  have eqX : panel (X.col 0) (X.col 1) = X := by
    ext a k
    fin_cases k <;> rfl
  refine ⟨L,X.col 0,X.col 1,c,by omega,ordinary _,ordinary _,?_⟩
  rw [pair,eqX,← f]
  exact ⟨high,bound⟩

theorem peak_one (p : High G) (ij : i ≠ j) (e : Unusual G i j) :
    ∃ (L : List ℕ) (x y : Fin L.sum → ℚ), Core L ∧ L.sum = 25 ∧
      Ordinary x ∧ Ordinary y ∧ High (pair (model 6 L) x y 27 (G i j)) ∧
      G.det ≤ (pair (model 6 L) x y 27 (G i j)).det := by
  rcases ij.lt_or_gt with h|h
  · exact peak_one_lt p h e
  rw [mirror p.pd i j]
  exact peak_one_lt p h (by unfold Unusual;rw [mirror p.pd];exact e)

def maximumFor (t : ℚ) := if t = -5 then negMax else posMax

theorem single_bound (p : High G) (ij : i ≠ j) (e : Unusual G i j) :
    G.det ≤ (4:ℚ)^26 * maximumFor (G i j) := by
  obtain ⟨L,x,y,c,size,hx,hy,h,ge⟩ := peak_one p ij e
  have r : Relax 27 (model 6 L) := (realization (h:=6) (by decide) c.valid c.small).1
  have f := high_frame r h
  have up : (d (P L) (M L):ℚ) * score 27 (form L x x) (form L y y) (form L x y)
      (G i j) ≤ 16 * maximumFor (G i j) := by
    rcases e with q|q
    · rw [q] at f ⊢
      exact c.neg_pair size hx hy f
    · rw [q] at f ⊢
      unfold maximumFor
      rw [ite_eq_right (by norm_num : (7:ℚ) ≠ -5)]
      exact c.pos_pair size hx hy f
  apply ge.trans
  rw [pair_det c.pd]
  have a := c.det
  rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at a
  unfold form at up
  linarith only [up,congrArg (· * score 27 (q (model 6 L) x x) (q (model 6 L) y y)
    (q (model 6 L) x y) (G i j)) a]

end Order27.Forced

namespace Order27
open Forced
variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : Mat ι} {i j : ι}

theorem Relax.exception_bound (r : Relax 27 G) (size : Fintype.card ι = 27)
    (ij : i ≠ j) (e : G i j = -5 ∨ G i j = 7) :
    G.det ≤ (4:ℚ)^26 * maximumFor (G i j) := by
  rcases le_total ((4:ℚ)^26 * R^2) G.det with hi|lo
  · exact single_bound ⟨r,size,level_low_iff.mpr hi⟩ ij e
  · apply lo.trans
    unfold maximumFor
    split <;> norm_num [R,negMax,posMax]

theorem Relax.neg_bound (r : Relax 27 G) (size : Fintype.card ι = 27)
    (ij : i ≠ j) (e : G i j = -5) : G.det ≤ (4:ℚ)^26 * negMax := by
  have t := r.exception_bound size ij (.inl e)
  rw [e] at t
  exact t

theorem Relax.pos_bound (r : Relax 27 G) (size : Fintype.card ι = 27)
    (ij : i ≠ j) (e : G i j = 7) : G.det ≤ (4:ℚ)^26 * posMax := by
  have t := r.exception_bound size ij (.inr e)
  rw [e,maximumFor,ite_eq_right (by norm_num : (7:ℚ) ≠ -5)] at t
  exact t

theorem candidate_exception_bounds {A : Exact.Sq 27} {k : ℕ}
    (c : Exact.Candidate A (2^26*k)) :
    (198087192576 ≤ k → (exceptional (liftQ A)).card ≤ 1) ∧
    (∀ i j, i ≠ j → A i j = -5 → k ≤ 201048595523) ∧
    (∀ i j, i ≠ j → A i j = 7 → k ≤ 200292781905) := by
  refine ⟨fun a => (candidate_high c a).at_most_one,fun i j ij e => ?_,fun i j ij e => ?_⟩
  · have t := (candidate_relax c).neg_bound (Fintype.card_fin _) ij (by simp [e])
    rw [candidate_det c] at t
    by_contra! high
    have u : (201048595524:ℚ)^2 ≤ (k:ℚ)^2 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt high) _
    norm_num [negMax] at t u
    linarith only [t,u]
  · have t := (candidate_relax c).pos_bound (Fintype.card_fin _) ij (by simp [e])
    rw [candidate_det c] at t
    by_contra! high
    have u : (200292781906:ℚ)^2 ≤ (k:ℚ)^2 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt high) _
    norm_num [posMax] at t u
    linarith only [t,u]

end Order27
