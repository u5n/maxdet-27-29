import Global29.SchurGeometry

/-!
# Numeric bounds for the scaled Schur pivots
-/
namespace Global29.Schur
open Upper29.Cover

namespace Data
variable {p : Plan} {x y F : ℤ}

theorem upper (h : Data p) (pos : 0 < x) (bound : p.u p.q p.q * x ≤ p.W^2) :
    1000*x ≤ 28076*p.W := by
  apply le_of_mul_le_mul_left _ h.scale
  nlinarith only [bound,mul_le_mul_of_nonneg_right h.enough pos.le]

theorem lower (h : Data p) (pd : 0 < p.D) (pos : 0 < x)
    (low : p.target < p.D*(x*y-F^2)) (up : y ≤ p.peak) :
    p.lo*p.W < 1000*x := by
  by_contra! no
  have peak : 0 ≤ p.peak := by
    have := h.enough_peak
    have a := h.low
    have b := h.scale
    nlinarith
  have a := mul_le_mul_of_nonneg_left up (show 0 ≤ 1000*x by omega)
  have b := mul_le_mul_of_nonneg_right no peak
  have total : 1000*(x*y - F^2) ≤ p.lo*p.peak*p.W := by
    nlinarith only [a,b,sq_nonneg F]
  have less := mul_le_mul_of_nonneg_left total pd.le
  have limit := mul_le_mul_of_nonneg_right h.limit h.scale.le
  rw [Plan.target] at low
  nlinarith only [low,less,limit]

theorem higher (h : Data p) (pd : 0 < p.D) (pos : 0 < y)
    (low : p.target < p.D*(x*y-F^2)) (xy : x ≤ y) :
    p.lo*p.W < 1000*y := by
  by_contra! no
  have cap : x ≤ p.peak := by have := h.enough_peak;omega
  rw [mul_comm x] at low
  exact not_lt.mpr no (h.lower pd pos low cap)

#print axioms lower
#print axioms higher
end Data
end Global29.Schur
