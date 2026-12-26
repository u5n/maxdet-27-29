import Types29.Checked
import Types29.Masks
import Types29.Prefix

/-!
# Exhaustion of the weighted block search

Size coverage, each pair range, the two prefix tests, the exact
square, and the four terminal cases are connected here.
-/
namespace Types29
open Exact Matrix

theorem no_gap {d : ℤ} (sq : ∃ a : ℤ, d = a ^ 2) : Scalar.gap d = false := by
  obtain ⟨a,rfl⟩ := sq
  unfold Scalar.gap
  rw [decide_eq_false_iff_not]
  rintro ⟨u,v⟩
  have gapFree (t : ℤ) (x : t*t < a^2) (y : a^2 < (t+1)*(t+1)) : False := by
    have pos : 0 ≤ t := by nlinarith only [x,y]
    have lo : -a ≤ t ∧ a ≤ t := by
      constructor
      · by_contra! k
        have w : t+1 ≤ -a := by omega
        have m := pow_le_pow_left₀ (show 0 ≤ t+1 by omega) w 2
        nlinarith only [y,m]
      · by_contra! k
        have w : t+1 ≤ a := by omega
        have m := pow_le_pow_left₀ (show 0 ≤ t+1 by omega) w 2
        nlinarith only [y,m]
    nlinarith only [x,mul_nonneg (sub_nonneg.mpr lo.1) (sub_nonneg.mpr lo.2)]
  exact gapFree _ u v

variable {X : Sq 29} {f : I → J} {C : Sq 5}

namespace Frame
open Scalar

theorem part (t : Frame X f C) : shape (sizes f) ∈ shapes := by
  apply partition
  · have sum := count_total f
    rw [Fin.sum_univ_five] at sum
    exact sum
  · exact ⟨t.sorted (show (3:J) ≤ 4 by decide),t.sorted (show (2:J) ≤ 3 by decide),
      t.sorted (show (1:J) ≤ 2 by decide),t.sorted (show (0:J) ≤ 1 by decide)⟩
  exact count_positive t.sur 4

set_option maxHeartbeats 3000000 in
theorem known (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Known (shape (sizes f)) (code C) := by
  have n := t.narrow high
  have q := List.all_eq_true.mp tested _ t.part
  rw [level1,decide_eq_false (t.clean1 n),Bool.false_or] at q
  have k := List.all_eq_true.mp q _ (t.pair high 0 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level2,t.clean2 n,Bool.false_or] at k
  have k := List.all_eq_true.mp k _ (t.pair high 0 2 1 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have k := List.all_eq_true.mp k _ (t.pair high 1 2 0 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level3,t.clean3 n,Bool.false_or,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => (t.prefix3 high).not_gt (of_decide_eq_true e))
  have k := List.all_eq_true.mp k _ (t.pair high 0 3 1 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have k := List.all_eq_true.mp k _ (t.pair high 1 3 0 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have k := List.all_eq_true.mp k _ (t.pair high 2 3 0 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level4,t.clean4 n,Bool.false_or,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => (t.prefix4 high).not_gt (of_decide_eq_true e))
  have k := List.all_eq_true.mp k _ (t.pair high 0 4 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have k := List.all_eq_true.mp k _ (t.pair high 1 4 0 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have k := List.all_eq_true.mp k _ (t.pair high 2 4 0 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide))
  have k := List.all_eq_true.mp k _ (t.pair high 3 4 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨x,hx,_⟩ := t.square
  simp only [leaf,decide_eq_false (t.prefix5 high).not_gt,t.quotient,
    no_gap ⟨x,hx⟩,t.clean5 n,Bool.false_or] at k
  exact of_decide_eq_true k

end Frame

theorem Frame.to_case (t : Frame X f C) {s : Scalar.Shape} {k : Scalar.Code}
    (hs : Scalar.shape (sizes f) = s) (hk : Scalar.code C = k) :
    Model X f s.expand k.expand := by
  rw [← hs,← hk,Scalar.unpack,Scalar.restore C t.self t.reversed]
  exact t.toModel

theorem Frame.four (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Model X f s320 C320 ∨ Model X f s323 C323 ∨ Model X f s328 C328 ∨ Model X f s335 C335 := by
  rcases t.known high with h|h|h|h
  · exact .inl (t.to_case h.1 h.2)
  · exact .inr (.inl (t.to_case h.1 h.2))
  · exact .inr (.inr (.inl (t.to_case h.1 h.2)))
  · exact .inr (.inr (.inr (t.to_case h.1 h.2)))

#print axioms Frame.four
end Types29
