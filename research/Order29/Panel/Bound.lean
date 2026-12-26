import Order29.Panel.Box
import Order29.Panel.Full

/-!
# Exclusion of a 27-row panel at the order-29 record

The statement of `bound` has no hypotheses on normalization,
nonsingularity, row ordering, or membership in a generated catalogue.
The transposed statement is `column_bound`.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

theorem Data.bound (h : Data X T) (c : Candidate (gram X) X.det.natAbs) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  by_cases nf : ∀ i, col X T i ≠ 27
  · obtain ⟨j,k,h'⟩ := h.special nf
    obtain ⟨q,r,s,n,m⟩ := h'.plane
    exact h.cap c q r 2695 1260 n m s.volume s.box (by decide) (by decide)
  push Not at nf
  obtain ⟨i,a⟩ := nf
  exact h.full_cap c a

def Panel (X : Sq 29) (T : SetN 29) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → |gram X i j| = 1

theorem prepare (s : Signs X) (nz : X.det ≠ 0) (pl : Panel X T) :
    ∃ Y : Sq 29, Signs Y ∧ Y.det ≠ 0 ∧ Y.det.natAbs = X.det.natAbs ∧
      Candidate (gram Y) Y.det.natAbs ∧ Flat.Plain (gram Y) T 1 := by
  let f i := ∏ j, X i j
  have p i : PM (f i) := pm_prod _ _ (s i)
  let Y : Sq 29 := Matrix.of fun i j => f i * X i j
  have sy : Signs Y := fun i j => pm_mul (p i) (s i j)
  have eq : Y.det.natAbs = X.det.natAbs := by
    have e : Y.det = (∏ i, f i) * X.det := Matrix.det_mul_column f X
    rw [e]
    rcases pm_prod _ Finset.univ p with a|a <;> simp [a]
  have ny : Y.det ≠ 0 := by omega
  have rows (i) : ∏ j, Y i j = 1 := by
    change ∏ j, f i * X i j = 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,Fintype.card_fin,
      pm_odd (p i) (by decide)]
    exact pm_sq (p i)
  have mod (i j) : 4 ∣ gram Y i j - (29:ℤ) := by
    have e := pm_mod (fun k => Y i k * Y j k) Finset.univ
      (fun k => pm_mul (sy i k) (sy j k))
    rw [Finset.prod_mul_distrib,rows,rows,one_mul,add_sub_cancel_right,
      Finset.card_univ,Fintype.card_fin] at e
    exact e
  refine ⟨Y,sy,ny,eq,⟨gram_pd Y ny,?_,gram_diag sy,
      fun _ _ => gram_strict sy ny,mod,?_,⟨Y,rfl⟩⟩,?_⟩
  · simp [gram,transpose_mul]
  · rw [gram_det,Int.natCast_natAbs,sq_abs]
  intro i hi j hj ne
  have e : gram Y i j = (f i*f j) * gram X i j := by
    rw [gram_entry,gram_entry,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_mul_mul_comm _ _ _ _
  have mag : |gram Y i j| = 1 := by
    rw [e,abs_mul,pl i hi j hj ne,mul_one]
    rcases pm_mul (p i) (p j) with a|a <;> simp [a]
  have := mod i j
  rcases le_total 0 (gram Y i j) with g|g
  · rwa [abs_of_nonneg g] at mag
  rw [abs_of_nonpos g] at mag
  omega

/-- A whole family of 29 by 29 sign matrices is strictly suboptimal:
every matrix with 27 rows whose pairwise products have magnitude one. -/
theorem bound (s : Signs X) (sz : T.card = 27) (pl : Panel X T) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  by_cases nz : X.det = 0
  · simp [nz]
  obtain ⟨Y,sy,ny,eq,c,p⟩ := prepare s nz pl
  obtain ⟨Z,h,g,e⟩ := orient sy ny sz p
  rw [← eq,← e]
  exact h.bound (by rw [g,e];exact c)

theorem column_bound (s : Signs X) (sz : T.card = 27) (pl : Panel Xᵀ T) :
    X.det.natAbs ≤ 2^28 * (315*7^12) := by
  simpa only [det_transpose] using bound (trans_sign s) sz pl

theorem excludes (s : Signs X) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (sz : T.card = 27) : ¬ Flat.Plain (gram X) T 1 := by
  intro p
  have pl : Panel X T := fun i hi j hj n => by rw [p i hi j hj n,abs_one]
  exact (show 2^28 * (315*7^12) < (1188957517256767569920:ℕ) by decide).not_ge
    (high.trans (bound s sz pl))

end Exact.DoublePanel
