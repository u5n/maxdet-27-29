import Archive27.Profiles
import Archive29.Kernel

/-! The order-29 counterpart of the packed polynomial bound. In both
dimensions the factor 1024 allows all coefficients to be reduced before
packing, since 29² + 29 + 1 < 1024. -/

namespace Archive29

open Archive27 Finset

theorem score_bound29 {s : Shape} {x : Point s} (hs : s.sum ≤ 29) (hx : Box s x)
    {A : M} {b : V} {z m w : ℕ} (ha : ∀ i j, A i j ≤ m) (hb : ∀ i, b i ≤ m)
    (hz : z ≤ m) (hm : 0 < m) (hw : m * 1024 ≤ 2^w) :
    quad A b z x < 2^w := by
  let L := ∑ i : Fin s.length, x i
  have hL : L ≤ 29 := le_trans (box_total hx) hs
  have h₁ : lin b x ≤ m * 29 := by
    apply le_trans _ (Nat.mul_le_mul_left m hL)
    unfold lin L
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hb _)
  have h₂ : (∑ i : Fin s.length, ∑ j : Fin s.length, A i j * x i * x j) ≤
      m * 29 * 29 := by
    apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left m hL) hL)
    unfold L
    have hmL : m * (∑ i : Fin s.length, x i) = ∑ i : Fin s.length, m*x i :=
      Finset.mul_sum ..
    rw [hmL, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ha _ _))
  unfold quad
  omega

private theorem sumModEq {α : Type} {f g : α → ℤ} {m : ℤ} (t : Finset α)
    (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD m] := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert a t ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a).add ih

theorem polynomial_lane29 {w m : ℕ} {s : Shape} {x : Point s}
    (hw : 0 < w) (hs : s.sum ≤ 29) (hx : Box s x) (hm : 0 < m)
    (hwidth : m * 1024 ≤ 2^w) (ℓ : ZV) (A : ZM) (z : ℤ) :
    (lane w (polynomial w s ℓ m A z) (place s x) : ℤ) ≡
      energy A (signedSum ℓ x) - z [ZMOD (m : ℤ)] := by
  unfold polynomial
  rw [packQ_plot hw, lane_plot (fun _ h => score_bound29 hs h
    (fun _ _ => residue_le hm _) (fun _ => residue_le hm _) (residue_le hm _) hm hwidth) hx,
    expand]
  simp only [quad,lin,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  apply Int.ModEq.add _ (residue_mod hm _)
  apply Int.ModEq.add
  · apply sumModEq
    intro i
    apply sumModEq
    intro j
    exact ((residue_mod hm _).mul_right _).mul_right _
  · apply sumModEq
    intro i
    exact (residue_mod hm _).mul_right _

end Archive29
