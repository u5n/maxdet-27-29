import Six29.Tiles
import Six29.Masks
import Six29.Order
import Six29.Partials
import Six29.Distinct

/-!
# Exhaustion of the six-class search

Each test in the scalar search is justified separately. An actual
frame with six distinct classes, in the minimal order, must be a
member of the explicit terminal list.
-/
namespace Six29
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

variable {X : Sq 29} {f : I → J} {C : Sq 6}

namespace Frame
open Scalar

theorem part (t : Frame X f C) : shape (sizes f) ∈ shapes := by
  apply partition
  · have sum := count_total f
    rw [Fin.sum_univ_six] at sum
    exact sum
  · exact ⟨t.sorted (show (4:J) ≤ 5 by decide),t.sorted (show (3:J) ≤ 4 by decide),t.sorted (show (2:J) ≤ 3 by decide),
      t.sorted (show (1:J) ≤ 2 by decide),t.sorted (show (0:J) ≤ 1 by decide)⟩
  exact count_positive t.sur 5

set_option maxHeartbeats 6000000 in
theorem known_mem (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (h : 6 ≤ rowCount (gram X)) (ord : Ordered f C)
    (tested : shapes.all level1 = true) :
    (shape (sizes f),code C) ∈ known := by
  have n := t.narrow high
  have k := List.all_eq_true.mp tested _ t.part
  rw [level1,decide_eq_false (t.clean1 n),Bool.false_or] at k
  have k := List.all_eq_true.mp k _ (t.pair high 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level2,t.clean2 n,Bool.false_or] at k
  have k := List.all_eq_true.mp k _ (t.pair high 0 2 1 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex20 ord (of_decide_eq_true z))
    (fun z => t.partial20 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 1 2 0 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level3,t.clean3 n,Bool.false_or,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => (t.prefix3 high).not_gt (of_decide_eq_true e))
  have k := List.all_eq_true.mp k _ (t.pair high 0 3 1 2 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex30 ord (of_decide_eq_true z))
    (fun z => t.partial30 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 1 3 0 2 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex31 ord (of_decide_eq_true z))
    (fun z => t.partial31 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 2 3 0 1 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level4,t.clean4 n,Bool.false_or,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => (t.prefix4 high).not_gt (of_decide_eq_true e))
  have k := List.all_eq_true.mp k _ (t.pair high 0 4 1 2 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex40 ord (of_decide_eq_true z))
    (fun z => t.partial40 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 1 4 0 2 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex41 ord (of_decide_eq_true z))
    (fun z => t.partial41 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 2 4 0 1 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex42 ord (of_decide_eq_true z))
    (fun z => t.partial42 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 3 4 0 1 2 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [level5,t.clean5 n,Bool.false_or,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => (t.prefix5 high).not_gt (of_decide_eq_true e))
  have k := List.all_eq_true.mp k _ (t.pair high 0 5 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex50 ord (of_decide_eq_true z))
    (fun z => t.partial50 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 1 5 0 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex51 ord (of_decide_eq_true z))
    (fun z => t.partial51 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 2 5 0 1 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex52 ord (of_decide_eq_true z))
    (fun z => t.partial52 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 3 5 0 1 2 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [Bool.or_eq_true,Bool.or_eq_true] at k
  have k := k.resolve_left (fun e => e.elim
    (fun z => t.lex53 ord (of_decide_eq_true z))
    (fun z => t.partial53 high (of_decide_eq_true z)))
  have k := List.all_eq_true.mp k _ (t.pair high 4 5 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨x,hx,_⟩ := t.square
  simp only [leaf,decide_eq_false (t.prefix6 high).not_gt,t.quotient,
    no_gap ⟨x,hx⟩,t.clean6 n,t.unique h,Bool.false_or] at k
  exact of_decide_eq_true k

end Frame

theorem Frame.to_case (t : Frame X f C) {s : Scalar.Shape} {k : Scalar.Code}
    (hs : Scalar.shape (sizes f) = s) (hk : Scalar.code C = k) :
    Model X f s.expand k.expand := by
  rw [← hs,← hk,Scalar.unpack,Scalar.restore C t.self t.reversed]
  exact t.toModel

end Six29
