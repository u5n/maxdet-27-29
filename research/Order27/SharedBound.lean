import Order27.Values
import Order27.ThresholdCheck

/-! # A weighted trace bound for two negative pairs meeting at a point

The two outer points share a coordinate equal to −5, so their half-sum
has substantial inverse energy. We first remove one outer point at a
small cost. The two remaining columns are bounded with the positive
weight matrix having diagonal 14,26 and off-diagonal 5.
-/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary)

def short : ℚ := 15 - 2/27

def triangle (A C b : ℚ) := (27-A)*(short-C)-(5+b)^2

def weighted (A C b : ℚ) := 14*(27-A)+26*(short-C)-10*(5+b)

theorem two_leaves {a c b t : ℚ} (h : Frame a c b t)
    (common : 100/27 ≤ a+c+2*b) (letters : t = -1 ∨ t = 3) :
    score 27 a c b t ≤ (1304/27)*(short-a) ∨
    score 27 a c b t ≤ (1304/27)*(short-c) := by
  have m : (a+c)/2 < 77/27 := by
    by_contra! le
    have u := h.large.trans (h.envelope le)
    unfold low at u
    linarith only [u,sq_nonneg (t-b)]
  have e := h.envelope (le_refl ((a+c)/2))
  have sq : (77/27-(a+c)/2)^2 ≤ (t-b)^2 := by
    have pos := sub_nonneg.mpr m.le
    rcases letters with rfl|rfl
    · rw [← neg_sq (-1-b)]
      exact pow_le_pow_left₀ pos (by linarith only [common]) _
    · exact pow_le_pow_left₀ pos (by linarith only [(abs_le.mp h.cs).2]) _
  unfold short
  rcases le_total a c with le|le
  · left; linarith only [sq,e,le]
  · right; linarith only [sq,e,le]

theorem weight_det (A C b : ℚ) : 1356 * triangle A C b ≤ (weighted A C b)^2 := by
  let x := 27-A
  let y := short-C
  let h := 5+b
  change 1356*(x*y-h^2) ≤ (14*x+26*y-10*h)^2
  linarith only [sq_nonneg (196*x-140*h-314*y),sq_nonneg (14*h-5*y)]

theorem weight_positive {A C b : ℚ} (a : A < 27) (s : 0 < triangle A C b) :
    0 < weighted A C b := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr a.le)
  unfold triangle at s
  unfold weighted
  linarith only [s,sq_nonneg (14*(27-A)-5*(5+b)),sq_nonneg (5+b)]

namespace Core
variable {L : List ℕ} {x y : Fin L.sum → ℚ} (c : Core L)
include c

set_option maxHeartbeats 1600000 in
theorem shared_trace (hx : Ordinary x) (hy : Ordinary y) :
    (3640*W L-2130)/113 ≤ 14*form L x x + 26*form L y y + 10*form L x y := by
  have a := c.single_clear hx
  have b := c.single_clear hy
  have m := c.mean_clear hx hy
  have e := mul_nonneg c.positive.le (extra_nonnegative x)
  have f := mul_nonneg c.positive.le (extra_nonnegative y)
  let u := 113*(4*massOf L x - W L) + 43*D L
  let v := 113*(4*massOf L y - W L) + 83*D L
  have hu := sq_nonneg u
  have hv := sq_nonneg v
  have huv := sq_nonneg (u+v)
  apply le_of_mul_le_mul_left _ c.positive
  unfold u at hu huv
  unfold v at hv huv
  unfold form
  unfold D at a b m e f hu hv huv ⊢
  linarith only [a,b,m,e,f,hu,hv,huv]

theorem weighted_max (hx : Ordinary x) (hy : Ordinary y) :
    3051*P L*weighted (form L x x) (form L y y) (form L x y) ≤
      ((2242252*P L-98280*M L:ℕ):ℚ) := by
  apply le_trans _ (trunc _ _)
  push_cast
  rw [cast_M]
  have e := mul_le_mul_of_nonneg_left (c.shared_trace hx hy) (pp L).le
  unfold weighted short
  unfold P
  linarith only [e]

theorem shared_upper (size : L.sum = 24) (hx : Ordinary x) (hy : Ordinary y)
    (a : form L x x < 27) (s : 0 < triangle (form L x x) (form L y y) (form L x y)) :
    (d (P L) (M L):ℚ)*1304*triangle (form L x x) (form L y y) (form L x y) <
      64*(floor:ℚ)*27 := by
  have checked := pass24 (size ▸ c.valid) size
  rw [sharedTest,decide_eq_true_eq] at checked
  let A := form L x x
  let C := form L y y
  let b := form L x y
  let u := ((2242252*P L-98280*M L:ℕ):ℚ)
  have cap : (d (P L) (M L):ℚ)*1304*u^2 < 64*(floor:ℚ)*27*1356*(3051*(P L:ℚ))^2 := by
    unfold u
    exact_mod_cast checked
  have pp' : (0:ℚ) < P L := pp L
  have upper : (3051*(P L:ℚ))^2*(weighted A C b)^2 ≤ u^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (weight_positive a s).le)
      (c.weighted_max hx hy) _
  have e : (3051*(P L:ℚ))^2*(1356*triangle A C b) ≤ u^2 :=
    (mul_le_mul_of_nonneg_left (weight_det A C b) (sq_nonneg _)).trans upper
  have u' := (mul_le_mul_of_nonneg_left e
    (show (0:ℚ) ≤ d (P L) (M L)*1304 by positivity)).trans_lt cap
  apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ 1356*(3051*(P L:ℚ))^2 by positivity)
  change (d (P L) (M L):ℚ)*1304*triangle A C b*_ < _
  linarith only [u']

end Core
end Order27.Forced
