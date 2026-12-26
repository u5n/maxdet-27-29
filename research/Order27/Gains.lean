import Order27.Extremum

/-! # Quantitative gains of local corrections

All constants are rational. The negative exception uses the stronger
mixed-form lower bound 63/100. Separating the positive exception
gives an additional restriction on pairs containing a seven.
-/
namespace Order27

def low : ℚ := 75712/125
def top : ℚ := 611776/945

def advance (a b x : ℚ) := x + a * (x - b)
def step5 (x : ℚ) := advance (400/2137) (5421569/10000) x
def step7 (x : ℚ) := advance (1/5) 480 x
def step9 (x : ℚ) := advance (4/9) 468 x

theorem advance_mono {a b x y : ℚ} (ha : 0 ≤ a) (le : x ≤ y) :
    advance a b x ≤ advance a b y :=
  add_le_add le (mul_le_mul_of_nonneg_left (sub_le_sub_right le b) ha)

theorem step5_mono {x y : ℚ} (le : x ≤ y) : step5 x ≤ step5 y :=
  advance_mono (by norm_num) le

theorem step7_mono {x y : ℚ} (le : x ≤ y) : step7 x ≤ step7 y :=
  advance_mono (by norm_num) le

theorem step9_mono {x y : ℚ} (le : x ≤ y) : step9 x ≤ step9 y :=
  advance_mono (by norm_num) le

theorem step5_gt {x : ℚ} (h : low ≤ x) : x < step5 x := by
  unfold low at h
  unfold step5 advance
  linarith only [h]

theorem step5_le_step7 {x : ℚ} (h : low ≤ x) : step5 x ≤ step7 x := by
  unfold low at h
  unfold step5 step7 advance
  linarith only [h]

theorem step9_excess : top < step9 low := by norm_num [step9,advance,top,low]

theorem mixed_excess : top < step5 (step7 low) := by
  norm_num [step5,step7,advance,top,low]

theorem triple_excess : top < step5 (step5 (step5 low)) := by
  norm_num [step5,advance,top,low]

theorem advance_scaled {t a b x y : ℚ} (ht : 0 ≤ t) (le : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (gain : advance a b x ≤ y) :
    advance a b (t*x) ≤ t*y := by
  unfold advance at *
  linarith only [mul_le_mul_of_nonneg_left gain ht,
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr le)]

structure Frame (A C b z : ℚ) : Prop where
  a0 : 0 ≤ A
  c0 : 0 ≤ C
  a : A < 27
  c : C < 27
  cs : |b| ≤ (A+C)/2
  large : low ≤ score 27 A C b z

namespace Frame
variable {A C b z : ℚ} (f : Frame A C b z)
include f

theorem upper : score 27 A C b z ≤ 729 := by
  unfold score
  have aa := f.a0
  have cc := f.c0
  linarith only [mul_nonneg (sub_nonneg.mpr f.a.le) cc,aa,sq_nonneg (z-b)]

theorem envelope {q : ℚ} (hq : q ≤ (A+C)/2) :
    score 27 A C b z ≤ (27-q)^2 - (z-b)^2 := by
  unfold score
  have hi : 0 ≤ 54 - q - (A+C)/2 := by linarith only [hq,f.a,f.c]
  linarith only [mul_nonneg (sub_nonneg.mpr hq) hi,sq_nonneg (A-C)]

theorem mean_lt : (A+C)/2 < 3 := by
  by_contra! far
  have e := f.large.trans (f.envelope far)
  unfold low at e
  linarith only [e,sq_nonneg (z-b)]

theorem abs_lt : |b| < 3 := f.cs.trans_lt f.mean_lt

theorem gain_negative (hz : z ≤ -9) :
    step9 (score 27 A C b z) ≤ score 27 A C b (z+8) := by
  have sb := (_root_.abs_lt.mp f.abs_lt).1
  have env := f.envelope (show -b ≤ (A+C)/2 by linarith only [(_root_.abs_le.mp f.cs).1])
  have sq : (9+b)^2 ≤ (z-b)^2 := by
    linarith only [mul_nonneg (show 0 ≤ -9-z by linarith only [hz])
      (show 0 ≤ 9 + 2*b - z by linarith only [hz,sb])]
  unfold score at env
  unfold step9 advance score
  linarith only [env,sq,hz]

theorem gain_positive (hz : 9 ≤ z) :
    step9 (score 27 A C b z) ≤ score 27 A C b (z-8) := by
  have sb := (_root_.abs_lt.mp f.abs_lt).2
  have env := f.envelope (_root_.abs_le.mp f.cs).2
  have sq : (9-b)^2 ≤ (z-b)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ 9 - 2*b + z by linarith only [hz,sb])]
  unfold score at env
  unfold step9 advance score
  linarith only [env,sq,hz]

theorem gain_five (hz : z = -5) (plus : 63/100 ≤ (A+C)/2 + b) :
    step5 (score 27 A C b z) ≤ score 27 A C b (-1) := by
  subst z
  have env := f.envelope (show 63/100 - b ≤ (A+C)/2 by linarith only [plus])
  unfold score at env
  unfold step5 advance score
  linarith only [env]

theorem gain_seven (hz : z = 7) :
    step7 (score 27 A C b z) ≤ score 27 A C b 3 := by
  subst z
  have env := f.envelope (_root_.abs_le.mp f.cs).2
  unfold score at env
  unfold step7 advance score
  linarith only [env]

end Frame
end Order27
