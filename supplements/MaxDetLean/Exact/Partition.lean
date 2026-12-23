import Exact.Search

/-! The finite partition calculation in the order 27 relaxation.
This is a calculation over partitions, not the block extremum lemma. -/
namespace Exact.Blocks

def fits (cap : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => decide (0 < r ∧ r ≤ cap) && fits r rs

def c (r : ℕ) := 6^(r-1) * (6+r)
def weight (p w : ℕ) : List ℕ → ℕ
  | [] => 4*p-w
  | r :: rs => weight (p*c r) (w*c r + p*r*6^(r-1)) rs

/-- Enumerate by whether the current largest allowed part occurs.
If the fuel runs out the result is a failure. -/
def bound (u : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, m, r, p, w =>
    if m = 0 then decide (4*p-w ≤ u)
    else if r = 0 then true
    else bound u f m (r-1) p w &&
      (if r ≤ m then bound u f (m-r) r (p*c r) (w*c r + p*r*6^(r-1)) else true)

theorem sound {u f m r p w : ℕ} (h : bound u f m r p w = true)
    (L : List ℕ) (hl : fits r L = true) (hs : L.sum = m) : weight p w L ≤ u := by
  induction f generalizing m r p w L with
  | zero => simp [bound] at h
  | succ f ih =>
    cases L with
    | nil =>
      simp only [List.sum_nil] at hs
      subst m
      simpa [bound,weight] using h
    | cons a L =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [List.sum_cons] at hs
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      simp only [bound, ite_eq_right hm, ite_eq_right hr, Bool.and_eq_true] at h
      by_cases e : a = r
      · subst a
        have le : r ≤ m := by omega
        rw [ite_eq_left le] at h
        exact ih h.2 L hl.2 (by omega)
      · apply ih h.1 _ _ (List.sum_cons.trans hs)
        simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega,hl.2⟩

def Best (n u : ℕ) : Prop :=
  (∀ L : List ℕ, fits n L = true → L.sum = n → weight 1 0 L ≤ u) ∧
  ∃ L : List ℕ, fits n L = true ∧ L.sum = n ∧ weight 1 0 L = u

set_option maxRecDepth 15000
set_option maxHeartbeats 30000000
theorem best25 : Best 25 1036520917757853696000 := by
  refine ⟨sound (f:=51) (by decide +kernel), [4,4,4,4,3,3,3], ?_⟩
  decide +kernel

theorem best27 : Best 27 41939062234274385100800 := by
  refine ⟨sound (f:=55) (by decide +kernel), [5,5,5,4,4,4], ?_⟩
  decide +kernel

theorem record : weight 1 0 [7,7,7,6] = 198087192576 ^ 2 := by decide +kernel
end Exact.Blocks
