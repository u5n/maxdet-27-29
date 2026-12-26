import Order27.Projection

/-! # Comparing projected columns from distinct exceptional pairs

A key point is that the two columns tested below may come from
different pairs. This will force a determinant loss when coupling
two residual two-by-two Schur blocks.
-/
namespace Order27.Forced
open Extensions (Ordinary digits)

variable {L : List ℕ} {x y u v : Fin L.sum → ℚ} {n : ℕ}

abbrev sameDigits (L : List ℕ) (x u : Fin L.sum → ℚ) := decide (digits L x = digits L u)
abbrev mixedNum (L : List ℕ) (x u : Fin L.sum → ℚ) :=
  cross (P L) (M L) (count L x) (count L u) (sameDigits L x u)
abbrev pairNum (L : List ℕ) (x u : Fin L.sum → ℚ) :=
  numerator (P L) (M L) (count L x) (count L u) (sameDigits L x u)
abbrev diagNum (L : List ℕ) (x : Fin L.sum → ℚ) := num (P L) (M L) (count L x)
abbrev Z (L : List ℕ) := z (P L) (M L)
abbrev B (L : List ℕ) := den (P L) (M L)

namespace Projection
variable (a : Projection n L x y)
include a

theorem diagonal : (diagNum L x:ℚ) = (Z L:ℚ)*form L x x :=
  a.core.exact_form a.hx a.pure.2

theorem complement :
    ((27*Z L-diagNum L x:ℕ):ℚ) = (Z L:ℚ)*(27-form L x x) := by
  have t : diagNum L x ≤ 27*Z L := by
    have le : (diagNum L x:ℚ) ≤ 27*Z L := by
      rw [a.diagonal,mul_comm (27:ℚ)]
      exact mul_le_mul_of_nonneg_left a.a.le a.core.z_pos.le
    exact_mod_cast le
  rw [Nat.cast_sub t,Nat.cast_mul,Nat.cast_ofNat,a.diagonal]
  ring

theorem cross_le (h : Projection n L u v) (lo : 0 ≤ 5+form L x u) :
    (mixedNum L x u:ℚ) ≤ 2*Z L*(5+form L x u) := by
  by_cases same : digits L x = digits L u
  · have eq := binary_unique a.hx h.hx a.pure.1 same
    subst u
    rw [mixedNum,cross,ite_eq_left (by simp [sameDigits])]
    push_cast
    rw [a.core.exact_form a.hx a.pure.2]
    exact le_of_eq (by unfold form Z;ring)
  · rw [mixedNum,cross,ite_eq_right (by simp [sameDigits,same])]
    by_cases nz : diagNum L x+diagNum L u ≤
        10*Z L+4*middle (P L) (M L) (count L x) (count L u)
    · rw [Nat.cast_sub nz]
      push_cast
      rw [a.core.exact_form a.hx a.pure.2,a.core.exact_form h.hx h.pure.2]
      unfold Z
      linarith only [a.core.mixed_form a.hx h.hx]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge nz),Nat.cast_zero]
      exact mul_nonneg (by positivity) lo

theorem score_le (lo : 0 ≤ 5+form L x y) :
    (B L:ℚ)*testScore L x y ≤ pairNum L x y := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (a.cross_le a.swap lo) 2
  unfold pairNum numerator
  apply le_trans _ (trunc _ _)
  change _ ≤ ((4*(27*Z L-diagNum L x)*(27*Z L-diagNum L y):ℕ):ℚ) -
    ((mixedNum L x y^2:ℕ):ℚ)
  rw [Nat.cast_mul,Nat.cast_mul,a.complement,a.swap.complement,Nat.cast_pow,Nat.cast_ofNat]
  unfold B den testScore score
  push_cast
  unfold Z at h ⊢
  linarith only [h]

end Projection

theorem neg_single_bound (a : Projection 25 L x y) (lo : 0 ≤ 5+form L x y) :
    (d (P L) (M L):ℚ)*testScore L x y ≤ 16*negMax := by
  have test := a.pair_test
  rw [pairTest,ite_eq_left rfl,decide_eq_true_eq] at test
  have u : (d (P L) (M L):ℚ)*pairNum L x y ≤ 16*negMax*(B L:ℚ) := by exact_mod_cast test
  have zp : (0:ℚ) < Z L := a.core.z_pos
  have bp : (0:ℚ) < B L := by unfold B den;push_cast;unfold Z at zp;positivity
  apply le_of_mul_le_mul_right _ bp
  exact (le_of_eq (by ring : (d (P L) (M L):ℚ)*testScore L x y*B L =
    d (P L) (M L)*((B L:ℚ)*testScore L x y))).trans
    ((mul_le_mul_of_nonneg_left (a.score_le lo) a.core.d_pos.le).trans u)

theorem paired_tests (a : Projection 23 L x y) (h : Projection 23 L u v) :
    239*Z L ≤ 25*mixedNum L x u ∧ diagNum L x+diagNum L u ≤ 4*Z L ∧
      6*Z L ≤ 5*diagNum L x ∧
      d (P L) (M L)*pairNum L x u^2*(184900-169) < 256*floor*184900*(B L)^2 := by
  have test := a.passed.2 _ a.eligible _ h.eligible
  simp only [pairTest,ite_eq_right (by decide : 23≠25),Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨test.1.1.1,test.1.1.2,test.1.2,test.2⟩

theorem separation (a : Projection 23 L x y) (h : Projection 23 L u v) :
    6/5 ≤ form L x x ∧ -11/50 ≤ form L x u ∧ form L x u ≤ 2 := by
  obtain ⟨gap,cap,diag,_⟩ := paired_tests a h
  have zp : (0:ℚ) < Z L := a.core.z_pos
  have di : 6*(Z L:ℚ) ≤ 5*diagNum L x := by exact_mod_cast diag
  have co : (diagNum L x:ℚ)+diagNum L u ≤ 4*Z L := by exact_mod_cast cap
  rw [a.diagonal] at di co
  rw [h.diagonal] at co
  have ave : form L x x+form L u u ≤ 4 := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [co]
  have cs : |form L x u| ≤ 2 := (q_abs a.core.pd x u).trans (by
    unfold form at ave
    linarith only [ave])
  have num : 239*(Z L:ℚ) ≤ 25*mixedNum L x u := by exact_mod_cast gap
  have le := a.cross_le h (by linarith only [(abs_le.mp cs).1])
  refine ⟨le_of_mul_le_mul_left ?_ zp,le_of_mul_le_mul_left ?_ zp,(abs_le.mp cs).2⟩
  · linarith only [di]
  · linarith only [num,le]

theorem disjoint_bound (a : Projection 23 L x y) :
    (d (P L) (M L):ℚ)*(testScore L x y)^2*(184900-169) < 256*floor*184900 := by
  have t := (paired_tests a a.swap).2.2.2
  have cap : (d (P L) (M L):ℚ)*(pairNum L x y:ℚ)^2*(184900-169) <
      256*floor*184900*(B L:ℚ)^2 := by
    norm_num only [Nat.reduceSub] at t
    norm_num only [show (184900:ℚ)-169 = 184731 by norm_num]
    exact_mod_cast t
  have zp : (0:ℚ) < Z L := a.core.z_pos
  have bp : (0:ℚ) < B L := by unfold B den;push_cast;unfold Z at zp;positivity
  have low := (separation a a.swap).2.1
  have upper := a.score_le (by linarith only [low])
  have sq := pow_le_pow_left₀ (mul_nonneg bp.le a.pos.le) upper 2
  have final := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq a.core.d_pos.le)
    (by norm_num : (0:ℚ) ≤ 184900-169)).trans_lt cap
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (B L:ℚ))
  linarith only [final]

end Order27.Forced
