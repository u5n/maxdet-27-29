import Panel26.Hull.Attain
import Panel26.Hull.Cap
import Panel26.Hull.Bound
import Panel26.Projection

/-!
# The exact order-29 optimum under a panel constraint

For each requested row-panel size from 26 to 28 the same value is
attained. The extremizing example has a 28-row panel and a 26-column
panel simultaneously. A constant column on 26 equally oriented rows
forces a strict loss.
-/
namespace Panel26.Hull
open Exact Anchor Matrix
variable {X : Sq 29} {T : SetN 29}

theorem strict_or_short (h : Data X T) :
    Short X T ∨ X.det.natAbs < 2^28 * (315*7^12) := by
  by_cases f : Short X T
  · exact .inl f
  right
  unfold Short at f
  push Not at f
  obtain ⟨i,v⟩ := f
  have w := h.bound i
  by_cases t : b X T i = 13
  · exact below h.signs h.size h.plain (positive_column h t)
  rw [abs_le] at w
  have n : b X T i = -13 := by
    rcases le_total 0 (b X T i) with e|e
    · rw [abs_of_nonneg e] at v;omega
    rw [abs_of_nonpos e] at v;omega
  have g : gram (-X) = gram X := by simp [gram]
  have d : Data (-X) T := by
    refine ⟨fun i j => ?_,h.size,by rw [g];exact h.plain⟩
    rcases h.signs i j with u|u <;> simp [u]
  have b' : b (-X) T i = 13 := by
    have e := d.two_b i
    have a : Exact.Panel.col (-X) T i = -Exact.Panel.col X T i := by
      simp [Exact.Panel.col]
    rw [a,← h.two_b,n] at e
    omega
  have u := below d.signs d.size d.plain (positive_column d b')
  simpa [Matrix.det_neg] using u

theorem plain_cap (h : Data X T) : X.det.natAbs ≤ 2^28 * (315*7^12) := by
  by_cases nz : X.det = 0
  · simp [nz]
  rcases strict_or_short h with nf|d
  · obtain ⟨F⟩ := h.frame
    obtain ⟨r,s,H,K,rs,e⟩ := F.split nz
    obtain ⟨L,t,p⟩ := Counts.classification e nf rs
    exact Counts.volume e.second nz (bound p t)
  exact d.le

theorem panel_cap (s : Signs X) (sz : 26 ≤ T.card) (pl : DoublePanel.Panel X T) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  by_cases nz : X.det = 0
  · simp [nz]
  obtain ⟨S,h,t⟩ := Finset.exists_subset_card_eq sz
  have p : DoublePanel.Panel X S := fun i hi j hj e => pl i (h hi) j (h hj) e
  obtain ⟨Y,sy,_,eq,_,q⟩ := DoublePanel.prepare s nz p
  rw [← eq]
  exact plain_cap ⟨sy,t,q⟩

theorem dual_cap (s : Signs X) (sz : 26 ≤ T.card) (pl : DoublePanel.Panel Xᵀ T) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  simpa only [det_transpose] using panel_cap (trans_sign s) sz pl

theorem exact_panel (n : ℕ) (lo : 26 ≤ n) (hi : n ≤ 28) :
    (∀ Y : Sq 29, Signs Y → ∀ S : SetN 29, S.card = n →
      (DoublePanel.Panel Y S ∨ DoublePanel.Panel Yᵀ S) →
      Y.det.natAbs ≤ 2^28 * (315*7^12)) ∧
    (∃ Y : Sq 29, Signs Y ∧ Y.det.natAbs = 2^28 * (315*7^12) ∧
      (∃ S : SetN 29, S.card = n ∧ DoublePanel.Panel Y S) ∧
      ∃ U : SetN 29, U.card = 26 ∧ DoublePanel.Panel Yᵀ U) := by
  constructor
  · intro Y sy S size p
    rw [← size] at lo
    exact p.elim (panel_cap sy lo) (dual_cap sy lo)
  have enough : n ≤ Attain.T.card := by rw [Attain.size.1];exact hi
  obtain ⟨S,h,t⟩ := Finset.exists_subset_card_eq enough
  exact ⟨Attain.X,Attain.signs,Attain.value,
    ⟨S,t,fun i hi' j hj e => Attain.rows i (h hi') j (h hj) e⟩,
    ⟨Attain.S,Attain.size.2,Attain.columns⟩⟩

#print axioms strict_or_short
#print axioms panel_cap
#print axioms dual_cap
#print axioms exact_panel

end Panel26.Hull
