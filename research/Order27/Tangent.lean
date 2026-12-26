import Order27.Pure

/-! # Weighted trace inequalities for fixed exceptional edges

For a negative pair the two Schur axes are the column sum and the
column difference. We give them weights 3 and 2. This yields both a
continuous bound depending on the partition alone and a stronger
one-column constraint retaining the split penalty and mass.
-/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary)

def bulk (A C b : ℚ) := 1560 - 30*(A+C) - 12*b

def estimate (L : List ℕ) := 1592 - 50*W L

def individual (L : List ℕ) (x : Fin L.sum → ℚ) :=
  estimate L - extra L x - 4*(12*massOf L x-3*W L+2*D L)^2/(5*D L)

theorem bulk_positive {A C b : ℚ} (a : A < 27) (c : C < 27)
    (s : 0 < score 27 A C b (-5)) : 0 < bulk A C b := by
  by_contra! bad
  unfold bulk at bad
  unfold score at s
  have hi : 0 ≤ 5+b-(27-(A+C)/2) := by linarith only [bad,a,c]
  have lo : 0 ≤ 5+b+(27-(A+C)/2) := by linarith only [bad,a,c]
  linarith only [mul_nonneg hi lo,s,sq_nonneg (A-C)]

theorem weighted_negative (A C b : ℚ) :
    3456*score 27 A C b (-5) ≤ (bulk A C b)^2 := by
  have sq := sq_nonneg (3*(264-6*(A+C+2*b))-2*(384-6*(A+C-2*b)))
  unfold bulk score
  linarith only [sq,sq_nonneg (A-C)]

theorem weighted_positive {A C b : ℚ} (f : Frame A C b 7) :
    score 27 A C b 7 ≤ 680-40*((A+C)/2) := by
  have e := f.envelope (le_refl ((A+C)/2))
  have g : 0 ≤ (A+C)/2-b := sub_nonneg.mpr (abs_le.mp f.cs).2
  have j : 0 ≤ 14-(A+C)/2-b := by linarith only [g,f.mean_lt]
  linarith only [mul_nonneg g j,e]

variable {L : List ℕ} {x y : Fin L.sum → ℚ}

namespace Core
variable (c : Core L)
include c

theorem single_clear (hx : Ordinary x) :
    D L * (24*q (model 6 L) x x - (6*W L+48*massOf L x+extra L x)) =
      6*(4*massOf L x - W L)^2 := by
  rw [c.single hx, add_sub_cancel_left,mul_div_cancel₀ _ c.positive.ne']

theorem mean_clear (hx : Ordinary x) (hy : Ordinary y) :
    6*(2*massOf L x+2*massOf L y-W L)^2 ≤
    D L*(6*(q (model 6 L) x x + q (model 6 L) y y + 2*q (model 6 L) x y)-6*W L) := by
  have h := c.mean hx hy
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ c.positive,mul_comm _ (D L)] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem tangent (hx : Ordinary x) (hy : Ordinary y) :
    bulk (q (model 6 L) x x) (q (model 6 L) y y) (q (model 6 L) x y) ≤ individual L x := by
  unfold individual bulk estimate
  rw [le_sub_comm,div_le_iff₀ (show 0 < 5*D L by have := c.positive;positivity)]
  have a := c.single_clear hx
  have b := c.single_clear hy
  have m := c.mean_clear hx hy
  have e := mul_nonneg c.positive.le (extra_nonnegative y)
  have u := sq_nonneg (6*massOf L x+6*massOf L y-3*W L+2*D L -
    4*(massOf L x-massOf L y))
  unfold D at a b m e u ⊢
  linarith only [a,b,m,e,u]

theorem tangent_both (hx : Ordinary x) (hy : Ordinary y) :
    let z := bulk (q (model 6 L) x x) (q (model 6 L) y y) (q (model 6 L) x y)
    z ≤ individual L x ∧ z ≤ individual L y := by
  have left := c.tangent hx hy
  have right := c.tangent hy hx
  rw [q_symm c.pd y x,bulk,add_comm (q _ y y)] at right
  exact ⟨left,right⟩

theorem discount (x : Fin L.sum → ℚ) : individual L x ≤ estimate L - extra L x := by
  have := c.positive
  unfold individual
  exact sub_le_self _ (by positivity)

theorem ceiling (x : Fin L.sum → ℚ) : individual L x ≤ estimate L :=
  (c.discount x).trans (sub_le_self _ (extra_nonnegative x))

theorem positive_column (hx : Ordinary x) :
    24*(W L-1)+extra L x ≤ 24*q (model 6 L) x x := by
  have e := c.single_clear hx
  apply le_of_mul_le_mul_left _ c.positive
  have sq := sq_nonneg (4*massOf L x-W L+D L)
  unfold D at e sq ⊢
  linarith only [e,sq]

end Core
end Order27.Forced
