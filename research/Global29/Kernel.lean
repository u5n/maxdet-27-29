import Cover.Kernel

/-!
# Scalar certificate format for a tail of arbitrary length

The proposed rates have a common scale. If the full determinant
exceeds the target, each scaled one-point ratio is in (lo, hi]
and their mean is greater than avg. A distinguishing coordinate
with price k must pay at least slope*k − shift out of its hi allowance.
-/
namespace Global29
open Upper29

def scale : Int := 1048576

structure Rates where
  hi : Int
  lo : Int
  avg : Int
  slope : Int
  shift : Int
  stop : Nat

def gap (f s : Int) := max 0 (min (28+f-s) (3*(28+f)+s))

/-- Price numerator in units of 28 * (28+f) * b. -/
def charge (f g b k q : Int) : Int :=
  let s := f + 8*k - 12*q
  let v := f + 16*k - 8*q
  ((28+f)*v-s^2)*b + 28*(g*gap f s)^2

def demand (f l t : Int) := max (f-t) (2*f-(l+2)*t)

namespace Rates

def offer (a : Rates) (k : Int) : Int := a.hi+a.shift-a.slope*k

def test (a : Rates) (f g b : Int) (k : Nat) : Bool :=
  decide (a.hi ≤ a.offer k) || every (k+1) fun q =>
    decide (2*q < k) ||
    decide ((29*scale - max a.lo (a.offer k)) * (28*(28+f)*b) ≤
      scale * charge f g b k q)

def quota (a : Rates) (p f m l : Nat) : Bool :=
  let t := (28*(p-l+1))/(m+p-1)
  decide ((p:Int)*(a.hi-a.avg)+(l:Int)*a.shift ≤ a.slope*demand f l t)

def sound (a : Rates) (p f g m : Nat) (b D T : Int) : Bool :=
  decide (1 < m+p ∧ 0 < b ∧ 0 ≤ a.avg ∧ 0 ≤ a.slope ∧
    D*a.avg^p ≤ scale^p*T ∧ D*a.lo*a.hi^(p-1) ≤ scale^p*T ∧
    (29*scale-a.lo)*(28+(f:Int)) ≤ scale*((f:Int)+8*(a.stop:Int))) &&
  every (p+1) (a.quota p f m) &&
  every a.stop (a.test f g b)

end Rates
end Global29
