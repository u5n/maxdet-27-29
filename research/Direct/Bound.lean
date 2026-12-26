import Direct.Proof

/-!
# The two rejection tests

The first uses the forced-row capacity, the second the exact sum of
absolute Gram entries on the linked rectangle. The shifted column class
of the opposite Gram need not be the same as that of the input.
-/
namespace Direct.Row
open Exact Exact.Fibre Matrix
variable {a : Row} {X : Sq 29} {T : SetI 29}

theorem Valid.energy (h : Valid a) :
    a.cost = boxSum a.G (Finset.Iio ⟨a.f,h.small⟩) := by
  let n : I := ⟨a.f,h.small⟩
  unfold Row.cost boxSum
  change total _ n.val = ∑ i ∈ Finset.Iio n, ∑ j ∈ Finset.Iio n, |a.G i j|
  rw [total_fin _ n]
  apply Finset.sum_congr rfl
  intro i _
  rw [show a.f = n.val by rfl,total_fin _ n]
  simp [G]

theorem Valid.exclude (h : Valid a) (s : Signs X) (g : gram X = a.G)
    (c : Class (gram Xᵀ) 28 T) (big : a.t ≤ T.card) : False := by
  let F := Finset.Iio (⟨a.f,h.small⟩ : I)
  have size : F.card = a.f := Fin.card_Iio _
  have mem (i) (hi : i ∈ F) : i.val < a.f :=
    (show i < (⟨a.f,h.small⟩ : I) from Finset.mem_Iio.mp hi)
  have e := h.cost
  by_cases w : a.forced = true
  · simp only [reject,w,↓reduceIte,decide_eq_true_eq] at e
    have fs (i) (hi : i ∈ F) : Forced (shift (gram X) 28) i := by
      rw [g]
      exact h.fixed w (mem _ hi)
    have b := c.capacity s fs (by decide)
    rw [size] at b
    have t : 28 < (a.f-1)*T.card := e.trans_le (Nat.mul_le_mul_left _ big)
    have p := h.pos
    zify at t
    rw [Nat.cast_sub (by omega : 1 ≤ a.f)] at t
    norm_num at b t
    exact t.not_ge b
  have rect : Rect (shift (gram X) 28) F := by
    intro i hi j hj
    rw [g]
    have v : a.forced = false := Bool.eq_false_iff.mpr w
    exact (h.link v (mem _ hi)).trans (h.link v (mem _ hj)).symm
  have b := c.energy s rect
  rw [size,g] at b
  simp only [reject,w,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,h.energy] at e
  exact (e.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast big :
    (a.t:ℤ) ≤ T.card) (sq_nonneg _))).not_ge b

end Direct.Row
