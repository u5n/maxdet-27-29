import Panel26.Basic

/-!
# A cubic envelope for the three-row projection bound

Let x,y,z be the absolute minors in the first two projected coordinates.
They lie in [0,392]. A distance estimate bounds the tail norm by a
symmetric cubic. The following proof certifies its envelope over the
entire real box by integer polynomial identities. There is no grid search.
-/
namespace Panel26.Cubic

def F (x y z : ℤ) : ℤ :=
  4*196*(x+y+z)^2 - 4*(x*y*(x+y)+x*z*(x+z)+y*z*(y+z)) + 3*196^2*(x+y+z)

def reduced (x t : ℤ) : ℤ :=
  4*196*(x+t)^2 - 4*x^2*t - 2*x*t^2 - t^3 + 3*196^2*(x+t)

theorem short {x t : ℤ} (hx : 0 ≤ x) (top : x ≤ 392)
    (ht : 0 ≤ t) (endpt : t ≤ 294) : reduced x t ≤ 24*196^3 := by
  have a : 0 ≤ 11*196^2 + 4*(196-t)*x - 2*t^2 := by
    nlinarith only [top,mul_nonneg (sub_nonneg.mpr endpt) hx,
      pow_le_pow_left₀ ht endpt 2]
  have e : 24*196^3 - reduced x t =
      (t-196)^2*(t+392) + (392-x)*(11*196^2 + 4*(196-t)*x - 2*t^2) := by
    unfold reduced;ring
  exact sub_nonneg.mp (e.symm ▸ add_nonneg (mul_nonneg (sq_nonneg _) (by omega))
    (mul_nonneg (sub_nonneg.mpr top) a) : 0 ≤ 24*196^3 - reduced x t)

theorem long (x : ℤ) {t : ℤ} (ht : 294 ≤ t) : reduced x t ≤ 24*196^3 := by
  let u := t-294
  have p : 0 ≤ u := sub_nonneg.mpr ht
  have q : 0 ≤ 4704*u^2-3457440*u+858367104 := by
    nlinarith only [sq_nonneg (2*u-735)]
  have d : 0 ≤ 12*u^4 + u*(4704*u^2-3457440*u+858367104) + 1106841792 :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg p q)) (by decide)
  have eq : 16*(t-196)*(24*196^3 - reduced x t) =
      (8*(t-196)*x-(8*196*t-2*t^2+3*196^2))^2 +
      (12*u^4 + u*(4704*u^2-3457440*u+858367104) + 1106841792) := by
    unfold u reduced;ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by omega : 0 < 16*(t-196))
  rw [eq]
  exact add_nonneg (sq_nonneg _) d

theorem largest {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (top : x ≤ 392) (a : y ≤ x) (b : z ≤ x) : F x y z ≤ 24*196^3 := by
  have diff : reduced x (y+z) - F x y z = (y-z)^2*(2*x-y-z) := by
    unfold reduced F;ring
  have upper : F x y z ≤ reduced x (y+z) :=
    sub_nonneg.mp (diff.symm ▸ mul_nonneg (sq_nonneg _) (by omega : 0 ≤ 2*x-y-z))
  rcases le_total (y+z) 294 with h|h
  · exact upper.trans (short hx top (add_nonneg hy hz) h)
  exact upper.trans (long _ h)

theorem envelope {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ 392) (uy : y ≤ 392) (uz : z ≤ 392) : F x y z ≤ 24*196^3 := by
  rcases le_total y x with a|a
  · rcases le_total z x with b|b
    · exact largest hx hy hz ux a b
    rw [show F x y z = F z x y by unfold F;ring]
    exact largest hz hx hy uz b (a.trans b)
  rcases le_total z y with b|b
  · rw [show F x y z = F y x z by unfold F;ring]
    exact largest hy hx hz uy a b
  rw [show F x y z = F z x y by unfold F;ring]
  exact largest hz hx hy uz (a.trans b) b

theorem finish {x y z N C : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ 392) (uy : y ≤ 392) (uz : z ≤ 392)
    (norm : 14*N ≤ 392*(x+y+z)^2 - 2*(x*y*(x+y)+x*z*(x+z)+y*z*(y+z)))
    (cs : C^2 ≤ 728*N) :
    28*(x+y+z) + C ≤ 70784 := by
  have h := envelope hx hy hz ux uy uz
  unfold F at h
  have e : 28*N + 3*196^2*(x+y+z) ≤ 24*196^3 := by linarith only [norm,h]
  have endpt : C^2 ≤ (70784-28*(x+y+z))^2 := by
    nlinarith only [cs,e,sq_nonneg (28*(x+y+z)-17276)]
  have pos : 0 ≤ 70784-28*(x+y+z) := by omega
  have cap := (sq_le_sq₀ (abs_nonneg C) pos).mp (by rwa [sq_abs])
  have := le_abs_self C
  omega

end Panel26.Cubic
