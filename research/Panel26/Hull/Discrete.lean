import Panel26.Constant

/-!
# The integral gap in the cubic envelope

At the continuous maximizer the largest minor equals 392 and the other
two equal 98. A 392 minor forces both of the remaining minors to be
multiples of 28. Outside this face the largest minor is at most 378.
This discreteness gives a strict improvement for the full-column case.
-/

namespace Panel26.Hull.Discrete
open Exact Matrix Panel26.Cubic

def Valid (x y z : ℤ) : Prop := x ≤ 378 ∨ (x = 392 ∧ 28 ∣ y ∧ 28 ∣ z)

private theorem gap {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (a : y ≤ x) (b : z ≤ x) (v : Valid x y z) (ht : y+z ≤ 294) :
    410000 ≤ ((y+z)-196)^2*((y+z)+392) +
      (392-x)*(11*196^2 + 4*(196-(y+z))*x - 2*(y+z)^2) + (y-z)^2*(2*x-y-z) := by
  rcases v with lo|⟨rfl,m,n⟩
  · have q : 96040 ≤ 11*196^2 + 4*(196-(y+z))*x - 2*(y+z)^2 := by
      nlinarith only [lo, mul_nonneg (sub_nonneg.mpr ht) hx,
        pow_le_pow_left₀ (add_nonneg hy hz) ht 2]
    have r := mul_le_mul (show (14:ℤ) ≤ 392-x by omega) q (by decide) (by omega)
    have u := mul_nonneg (sq_nonneg (y+z-196)) (by omega : 0 ≤ y+z+392)
    have w := mul_nonneg (sq_nonneg (y-z)) (by omega : 0 ≤ 2*x-y-z)
    linarith only [r,u,w]
  have e : (392:ℤ)-392=0 := by decide
  rw [e,zero_mul,add_zero]
  by_cases eq : y+z = 196
  · have q : 784 ≤ (y-z)^2 := by
      rcases show y-z ≤ -28 ∨ 28 ≤ y-z by omega with lo|hi
      · nlinarith only [lo,sq_nonneg (y-z+28)]
      nlinarith only [hi,sq_nonneg (y-z-28)]
    rw [eq,show 2*392-y-z = 588 by omega]
    linarith only [q]
  have w := mul_nonneg (sq_nonneg (y-z)) (by omega : 0 ≤ 2*392-y-z)
  apply le_add_of_le_of_nonneg _ w
  by_cases small : y+z ≤ 140
  · have q : 3136 ≤ (y+z-196)^2 := by nlinarith only [small,sq_nonneg (y+z-140)]
    exact le_trans (by decide : (410000:ℤ) ≤ 3136*392)
      (mul_le_mul q (by omega) (by decide) (by omega))
  have q : 784 ≤ (y+z-196)^2 := by
    rcases show y+z ≤ 168 ∨ 224 ≤ y+z by omega with lo|hi
    · nlinarith only [lo,sq_nonneg (y+z-168)]
    nlinarith only [hi,sq_nonneg (y+z-224)]
  exact le_trans (by decide : (410000:ℤ) ≤ 784*532)
    (mul_le_mul q (by omega) (by decide) (by omega))

private theorem long_gap (x : ℤ) {t : ℤ} (ht : 294 ≤ t) :
    410000 ≤ 24*196^3 - reduced x t := by
  let u := t-294
  have p : 0 ≤ u := sub_nonneg.mpr ht
  have q : 10000000 ≤ 4704*u^2-3457440*u+858367104 := by
    nlinarith only [sq_nonneg (2*u-735)]
  have d := mul_le_mul_of_nonneg_left q p
  have eq : 16*(t-196)*(24*196^3 - reduced x t) =
      (8*(t-196)*x-(8*196*t-2*t^2+3*196^2))^2 +
      (12*u^4 + u*(4704*u^2-3457440*u+858367104) + 1106841792) := by
    unfold u reduced;ring
  apply le_of_mul_le_mul_left _ (by omega : 0 < 16*(t-196))
  rw [eq]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  have r : t = u + 294 := by omega
  rw [r]
  linarith only [p,d,show 0 ≤ u^4 by positivity]

private theorem largest_gap {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (a : y ≤ x) (b : z ≤ x) (v : Valid x y z) :
    F x y z ≤ 24*196^3 - 410000 := by
  rcases le_total (y+z) 294 with ht|ht
  · have q := gap hx hy hz a b v ht
    unfold F
    linarith only [q]
  have diff : reduced x (y+z) - F x y z = (y-z)^2*(2*x-y-z) := by
    unfold reduced F;ring
  have e := mul_nonneg (sq_nonneg (y-z)) (by omega : 0 ≤ 2*x-y-z)
  linarith only [diff,e,long_gap x ht]

private theorem upper {x y z : ℤ} (v : Valid x y z) : x ≤ 392 := by
  unfold Valid at v
  omega

theorem finish {x y z N C : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (u : Valid x y z) (v : Valid y z x) (w : Valid z x y)
    (norm : 14*N ≤ 392*(x+y+z)^2 - 2*(x*y*(x+y)+x*z*(x+z)+y*z*(y+z)))
    (cs : C^2 ≤ 728*N) :
    28*(x+y+z) + C ≤ 70559 := by
  have h : F x y z ≤ 24*196^3 - 410000 := by
    rcases le_total y x with a|a
    · rcases le_total z x with b|b
      · exact largest_gap hx hy hz a b u
      rw [show F x y z = F z x y by unfold F;ring]
      exact largest_gap hz hx hy b (a.trans b) w
    rcases le_total z y with b|b
    · rw [show F x y z = F y z x by unfold F;ring]
      exact largest_gap hy hz hx b a v
    rw [show F x y z = F z x y by unfold F;ring]
    exact largest_gap hz hx hy (a.trans b) b w
  unfold F at h
  have e : 28*N + 3*196^2*(x+y+z) ≤ 24*196^3 - 410000 := by
    linarith only [norm,h]
  have endpt : C^2 ≤ (70559-28*(x+y+z))^2 := by
    nlinarith only [cs,e,sq_nonneg (28*(x+y+z)-17051)]
  have pos : 0 ≤ 70559-28*(x+y+z) := by
    have := upper u
    have := upper v
    have := upper w
    omega
  have cap := (sq_le_sq₀ (abs_nonneg C) pos).mp (by rwa [sq_abs])
  have := le_abs_self C
  omega

#print axioms finish

end Panel26.Hull.Discrete
