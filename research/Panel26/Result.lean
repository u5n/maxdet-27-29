import Panel26.Projection
import Panel26.Hull.Bound
import Panel26.Witness

/-!
# Exact largest near-orthogonal panel at the Solomon threshold

Any set of 26 rows or columns with all pairwise inner products of
absolute value one forces a strict loss at order 29. The record
matrix has 25 such rows and 25 such columns. This is a sharp result
about the panel size, independent of the global determinant question.
-/
namespace Panel26
open Exact Anchor Matrix
variable {X : Sq 29} {T : SetN 29}

theorem short_bound (h : Data X T) (nf : Short X T) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  by_cases nz : X.det = 0
  · simp [nz]
  obtain ⟨F⟩ := h.frame
  obtain ⟨r,s,H,K,rs,e⟩ := F.split nz
  obtain ⟨L,t,p⟩ := Counts.classification e nf rs
  exact Counts.volume e.second nz (Hull.bound p t)

theorem plain_bound (h : Data X T) :
    X.det.natAbs ≤ 2^28 * (316*7^12) := by
  rcases short_or_bound h with nf|v
  · exact (short_bound h nf).trans (by decide)
  exact v

theorem bound (s : Signs X) (sz : 26 ≤ T.card) (pl : DoublePanel.Panel X T) :
    X.det.natAbs ≤ 2^28 * (316*7^12) := by
  by_cases nz : X.det = 0
  · simp [nz]
  obtain ⟨S,h,t⟩ := Finset.exists_subset_card_eq sz
  have p : DoublePanel.Panel X S := fun i hi j hj e => pl i (h hi) j (h hj) e
  obtain ⟨Y,sy,_,eq,_,q⟩ := DoublePanel.prepare s nz p
  rw [← eq]
  exact plain_bound ⟨sy,t,q⟩

theorem column_bound (s : Signs X) (sz : 26 ≤ T.card) (pl : DoublePanel.Panel Xᵀ T) :
    X.det.natAbs ≤ 2^28 * (316*7^12) := by
  simpa only [det_transpose] using bound (trans_sign s) sz pl

theorem at_most (s : Signs X) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (pl : DoublePanel.Panel X T ∨ DoublePanel.Panel Xᵀ T) : T.card ≤ 25 := by
  by_contra q
  have n : 26 ≤ T.card := by omega
  have d := pl.elim (bound s n) (column_bound s n)
  exact (show 2^28 * (316*7^12) < (1188957517256767569920:ℕ) by decide).not_ge
    (high.trans d)

theorem sharp :
    (∀ Y : Sq 29, Signs Y → 1188957517256767569920 ≤ Y.det.natAbs →
      ∀ S : SetN 29, (DoublePanel.Panel Y S ∨ DoublePanel.Panel Yᵀ S) → S.card ≤ 25) ∧
    (∃ Y : Sq 29, Signs Y ∧ Y.det.natAbs = 1188957517256767569920 ∧
      ∃ S : SetN 29, S.card = 25 ∧ DoublePanel.Panel Y S ∧ DoublePanel.Panel Yᵀ S) :=
  ⟨fun _ s d _ p => at_most s d p,Example.X,Example.signs,Example.value,
    Example.T,Example.size,Example.rows,Example.columns⟩

#check sharp
#print axioms bound
#print axioms column_bound
#print axioms sharp
end Panel26
