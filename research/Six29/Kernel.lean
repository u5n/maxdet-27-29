import Init

/-!
# Integer arithmetic for the six-class generation

The diagonal entries are the norms of sums of rows in each class.
The determinant formulas expand a symmetric border by its last row
and column. All filters are connected to the matrix problem in the
companion proofs.
-/
namespace Six29.Scalar
set_option synthInstance.maxSize 24576

structure Shape where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  deriving DecidableEq

structure Code where
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int
  p : Int
  q : Int
  r : Int
  l : Int
  g : Int
  h : Int
  i : Int
  j : Int
  k : Int
  deriving DecidableEq

def outside : List Int := [-27,-23,-19,-15,-11,-7,-3,1,5,9,13,17,21,25]

def diag (a : Int) := a*(28+a)
def weight (s : Shape) := s.a*s.b*s.c*s.d*s.e*s.f
def target (s : Shape) := 734003200 * weight s
def pair (a b x : Int) := diag a*diag b - (a*b*x)*(a*b*x)
def rangeFor (s : Shape) (a b c d e f : Int) : List Int := outside.filter fun x =>
  decide (target s ≤ pair a b x * diag c * diag d * diag e * diag f)

def minor3 (a b c d e f g h i : Int) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def delta3 (a b c x y z : Int) := minor3 a x y x b z y z c

def delta4 (a b c d x y z u v w : Int) : Int :=
  delta3 a b c x y z * d
    - u*u*(b*c-z*z)
    + 2*u*v*(x*c-z*y)
    - 2*u*w*(x*z-b*y)
    - v*v*(a*c-y*y)
    + 2*v*w*(a*z-x*y)
    - w*w*(a*b-x*x)

def delta5 (a b c d e x y z u v w p q r l : Int) : Int :=
  delta4 a b c d x y z u v w * e
    - p*p*(minor3 b z v z c w v w d)
    + 2*p*q*(minor3 x z v y c w u w d)
    - 2*p*r*(minor3 x b v y z w u v d)
    + 2*p*l*(minor3 x b z y z c u v w)
    - q*q*(minor3 a y u y c w u w d)
    + 2*q*r*(minor3 a x u y z w u v d)
    - 2*q*l*(minor3 a x y y z c u v w)
    - r*r*(minor3 a x u x b v u v d)
    + 2*r*l*(minor3 a x y x b z u v w)
    - l*l*(minor3 a x y x b z y z c)

def delta2 (a b x : Int) := a*b-x*x

def cross (a b c d x y z u v w p q r l g h i j k : Int) :=
  delta4 a b c d x y z u v w * k
    - p*g*(minor3 b z v z c w v w d)
    + (p*h+q*g)*(minor3 x z v y c w u w d)
    - (p*i+r*g)*(minor3 x b v y z w u v d)
    + (p*j+l*g)*(minor3 x b z y z c u v w)
    - q*h*(minor3 a y u y c w u w d)
    + (q*i+r*h)*(minor3 a x u y z w u v d)
    - (q*j+l*h)*(minor3 a x y y z c u v w)
    - r*i*(minor3 a x u x b v u v d)
    + (r*j+l*i)*(minor3 a x y x b z u v w)
    - l*j*(minor3 a x y x b z y z c)

def D2 (s : Shape) (x : Int) :=
  delta2 (diag s.a) (diag s.b)
    (s.a*s.b*x)

def D2_2 (s : Shape) (y : Int) :=
  delta2 (diag s.a) (diag s.c)
    (s.a*s.c*y)

def D2_3 (s : Shape) (u : Int) :=
  delta2 (diag s.a) (diag s.d)
    (s.a*s.d*u)

def D2_4 (s : Shape) (p : Int) :=
  delta2 (diag s.a) (diag s.e)
    (s.a*s.e*p)

def D2_5 (s : Shape) (g : Int) :=
  delta2 (diag s.a) (diag s.f)
    (s.a*s.f*g)

def D3 (s : Shape) (x y z : Int) :=
  delta3 (diag s.a) (diag s.b) (diag s.c)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)

def D3_3 (s : Shape) (x u v : Int) :=
  delta3 (diag s.a) (diag s.b) (diag s.d)
    (s.a*s.b*x)
    (s.a*s.d*u) (s.b*s.d*v)

def D3_4 (s : Shape) (x p q : Int) :=
  delta3 (diag s.a) (diag s.b) (diag s.e)
    (s.a*s.b*x)
    (s.a*s.e*p) (s.b*s.e*q)

def D3_5 (s : Shape) (x g h : Int) :=
  delta3 (diag s.a) (diag s.b) (diag s.f)
    (s.a*s.b*x)
    (s.a*s.f*g) (s.b*s.f*h)

def D4 (s : Shape) (x y z u v w : Int) :=
  delta4 (diag s.a) (diag s.b) (diag s.c) (diag s.d)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.d*u) (s.b*s.d*v) (s.c*s.d*w)

def D4_4 (s : Shape) (x y z p q r : Int) :=
  delta4 (diag s.a) (diag s.b) (diag s.c) (diag s.e)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.e*p) (s.b*s.e*q) (s.c*s.e*r)

def D4_5 (s : Shape) (x y z g h i : Int) :=
  delta4 (diag s.a) (diag s.b) (diag s.c) (diag s.f)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.f*g) (s.b*s.f*h) (s.c*s.f*i)

def D5 (s : Shape) (x y z u v w p q r l : Int) :=
  delta5 (diag s.a) (diag s.b) (diag s.c) (diag s.d) (diag s.e)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.d*u) (s.b*s.d*v) (s.c*s.d*w)
    (s.a*s.e*p) (s.b*s.e*q) (s.c*s.e*r) (s.d*s.e*l)

def D5_5 (s : Shape) (x y z u v w g h i j : Int) :=
  delta5 (diag s.a) (diag s.b) (diag s.c) (diag s.d) (diag s.f)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.d*u) (s.b*s.d*v) (s.c*s.d*w)
    (s.a*s.f*g) (s.b*s.f*h) (s.c*s.f*i) (s.d*s.f*j)

def mixed5 (s : Shape) (x y z u v w p q r l g h i j k : Int) :=
  cross (diag s.a) (diag s.b) (diag s.c) (diag s.d)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.d*u) (s.b*s.d*v) (s.c*s.d*w)
    (s.a*s.e*p) (s.b*s.e*q) (s.c*s.e*r) (s.d*s.e*l)
    (s.a*s.f*g) (s.b*s.f*h) (s.c*s.f*i) (s.d*s.f*j) (s.e*s.f*k)

def D6 (s : Shape) (x y z u v w p q r l g h i j k : Int) :=
  (D5 s x y z u v w p q r l * D5_5 s x y z u v w g h i j -
    (mixed5 s x y z u v w p q r l g h i j k) ^ 2) / D4 s x y z u v w

def panel2 (s : Shape) (x : Int) : Bool :=
  decide ((25 < s.b) ∨
    (25 < s.a+s.b ∧ x = 1))

def panel3 (s : Shape) (x y z : Int) : Bool :=
  decide ((25 < s.c) ∨
    (25 < s.a+s.c ∧ y = 1) ∨
    (25 < s.b+s.c ∧ z = 1) ∨
    (25 < s.a+s.b+s.c ∧ x = 1 ∧ y = 1 ∧ z = 1))

def panel4 (s : Shape) (x y z u v w : Int) : Bool :=
  decide ((25 < s.d) ∨
    (25 < s.a+s.d ∧ u = 1) ∨
    (25 < s.b+s.d ∧ v = 1) ∨
    (25 < s.c+s.d ∧ w = 1) ∨
    (25 < s.a+s.b+s.d ∧ x = 1 ∧ u = 1 ∧ v = 1) ∨
    (25 < s.a+s.c+s.d ∧ y = 1 ∧ u = 1 ∧ w = 1) ∨
    (25 < s.b+s.c+s.d ∧ z = 1 ∧ v = 1 ∧ w = 1) ∨
    (25 < s.a+s.b+s.c+s.d ∧ x = 1 ∧ y = 1 ∧ u = 1 ∧ z = 1 ∧ v = 1 ∧ w = 1))

def panel5 (s : Shape) (x y z u v w p q r l : Int) : Bool :=
  decide ((25 < s.e) ∨
    (25 < s.a+s.e ∧ p = 1) ∨
    (25 < s.b+s.e ∧ q = 1) ∨
    (25 < s.c+s.e ∧ r = 1) ∨
    (25 < s.d+s.e ∧ l = 1) ∨
    (25 < s.a+s.b+s.e ∧ x = 1 ∧ p = 1 ∧ q = 1) ∨
    (25 < s.a+s.c+s.e ∧ y = 1 ∧ p = 1 ∧ r = 1) ∨
    (25 < s.a+s.d+s.e ∧ u = 1 ∧ p = 1 ∧ l = 1) ∨
    (25 < s.b+s.c+s.e ∧ z = 1 ∧ q = 1 ∧ r = 1) ∨
    (25 < s.b+s.d+s.e ∧ v = 1 ∧ q = 1 ∧ l = 1) ∨
    (25 < s.c+s.d+s.e ∧ w = 1 ∧ r = 1 ∧ l = 1) ∨
    (25 < s.a+s.b+s.c+s.e ∧ x = 1 ∧ y = 1 ∧ p = 1 ∧ z = 1 ∧ q = 1 ∧ r = 1) ∨
    (25 < s.a+s.b+s.d+s.e ∧ x = 1 ∧ u = 1 ∧ p = 1 ∧ v = 1 ∧ q = 1 ∧ l = 1) ∨
    (25 < s.a+s.c+s.d+s.e ∧ y = 1 ∧ u = 1 ∧ p = 1 ∧ w = 1 ∧ r = 1 ∧ l = 1) ∨
    (25 < s.b+s.c+s.d+s.e ∧ z = 1 ∧ v = 1 ∧ q = 1 ∧ w = 1 ∧ r = 1 ∧ l = 1) ∨
    (25 < s.a+s.b+s.c+s.d+s.e ∧ x = 1 ∧ y = 1 ∧ u = 1 ∧ p = 1 ∧ z = 1 ∧ v = 1 ∧ q = 1 ∧ w = 1 ∧ r = 1 ∧ l = 1))

def panel6 (s : Shape) (x y z u v w p q r l g h i j k : Int) : Bool :=
  decide ((25 < s.f) ∨
    (25 < s.a+s.f ∧ g = 1) ∨
    (25 < s.b+s.f ∧ h = 1) ∨
    (25 < s.c+s.f ∧ i = 1) ∨
    (25 < s.d+s.f ∧ j = 1) ∨
    (25 < s.e+s.f ∧ k = 1) ∨
    (25 < s.a+s.b+s.f ∧ x = 1 ∧ g = 1 ∧ h = 1) ∨
    (25 < s.a+s.c+s.f ∧ y = 1 ∧ g = 1 ∧ i = 1) ∨
    (25 < s.a+s.d+s.f ∧ u = 1 ∧ g = 1 ∧ j = 1) ∨
    (25 < s.a+s.e+s.f ∧ p = 1 ∧ g = 1 ∧ k = 1) ∨
    (25 < s.b+s.c+s.f ∧ z = 1 ∧ h = 1 ∧ i = 1) ∨
    (25 < s.b+s.d+s.f ∧ v = 1 ∧ h = 1 ∧ j = 1) ∨
    (25 < s.b+s.e+s.f ∧ q = 1 ∧ h = 1 ∧ k = 1) ∨
    (25 < s.c+s.d+s.f ∧ w = 1 ∧ i = 1 ∧ j = 1) ∨
    (25 < s.c+s.e+s.f ∧ r = 1 ∧ i = 1 ∧ k = 1) ∨
    (25 < s.d+s.e+s.f ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.a+s.b+s.c+s.f ∧ x = 1 ∧ y = 1 ∧ g = 1 ∧ z = 1 ∧ h = 1 ∧ i = 1) ∨
    (25 < s.a+s.b+s.d+s.f ∧ x = 1 ∧ u = 1 ∧ g = 1 ∧ v = 1 ∧ h = 1 ∧ j = 1) ∨
    (25 < s.a+s.b+s.e+s.f ∧ x = 1 ∧ p = 1 ∧ g = 1 ∧ q = 1 ∧ h = 1 ∧ k = 1) ∨
    (25 < s.a+s.c+s.d+s.f ∧ y = 1 ∧ u = 1 ∧ g = 1 ∧ w = 1 ∧ i = 1 ∧ j = 1) ∨
    (25 < s.a+s.c+s.e+s.f ∧ y = 1 ∧ p = 1 ∧ g = 1 ∧ r = 1 ∧ i = 1 ∧ k = 1) ∨
    (25 < s.a+s.d+s.e+s.f ∧ u = 1 ∧ p = 1 ∧ g = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.b+s.c+s.d+s.f ∧ z = 1 ∧ v = 1 ∧ h = 1 ∧ w = 1 ∧ i = 1 ∧ j = 1) ∨
    (25 < s.b+s.c+s.e+s.f ∧ z = 1 ∧ q = 1 ∧ h = 1 ∧ r = 1 ∧ i = 1 ∧ k = 1) ∨
    (25 < s.b+s.d+s.e+s.f ∧ v = 1 ∧ q = 1 ∧ h = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.c+s.d+s.e+s.f ∧ w = 1 ∧ r = 1 ∧ i = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.a+s.b+s.c+s.d+s.f ∧ x = 1 ∧ y = 1 ∧ u = 1 ∧ g = 1 ∧ z = 1 ∧ v = 1 ∧ h = 1 ∧ w = 1 ∧ i = 1 ∧ j = 1) ∨
    (25 < s.a+s.b+s.c+s.e+s.f ∧ x = 1 ∧ y = 1 ∧ p = 1 ∧ g = 1 ∧ z = 1 ∧ q = 1 ∧ h = 1 ∧ r = 1 ∧ i = 1 ∧ k = 1) ∨
    (25 < s.a+s.b+s.d+s.e+s.f ∧ x = 1 ∧ u = 1 ∧ p = 1 ∧ g = 1 ∧ v = 1 ∧ q = 1 ∧ h = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.a+s.c+s.d+s.e+s.f ∧ y = 1 ∧ u = 1 ∧ p = 1 ∧ g = 1 ∧ w = 1 ∧ r = 1 ∧ i = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.b+s.c+s.d+s.e+s.f ∧ z = 1 ∧ v = 1 ∧ q = 1 ∧ h = 1 ∧ w = 1 ∧ r = 1 ∧ i = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1) ∨
    (25 < s.a+s.b+s.c+s.d+s.e+s.f ∧ x = 1 ∧ y = 1 ∧ u = 1 ∧ p = 1 ∧ g = 1 ∧ z = 1 ∧ v = 1 ∧ q = 1 ∧ h = 1 ∧ w = 1 ∧ r = 1 ∧ i = 1 ∧ l = 1 ∧ j = 1 ∧ k = 1))

def duplicates (x y z u v w p q r l g h i j k : Int) : Bool :=
  decide ((x = 1 ∧ y = z ∧ u = v ∧ p = q ∧ g = h) ∨
    (y = 1 ∧ x = z ∧ u = w ∧ p = r ∧ g = i) ∨
    (z = 1 ∧ x = y ∧ v = w ∧ q = r ∧ h = i) ∨
    (u = 1 ∧ x = v ∧ y = w ∧ p = l ∧ g = j) ∨
    (v = 1 ∧ x = u ∧ z = w ∧ q = l ∧ h = j) ∨
    (w = 1 ∧ y = u ∧ z = v ∧ r = l ∧ i = j) ∨
    (p = 1 ∧ x = q ∧ y = r ∧ u = l ∧ g = k) ∨
    (q = 1 ∧ x = p ∧ z = r ∧ v = l ∧ h = k) ∨
    (r = 1 ∧ y = p ∧ z = q ∧ w = l ∧ i = k) ∨
    (l = 1 ∧ u = p ∧ v = q ∧ w = r ∧ j = k) ∨
    (g = 1 ∧ x = h ∧ y = i ∧ u = j ∧ p = k) ∨
    (h = 1 ∧ x = g ∧ z = i ∧ v = j ∧ q = k) ∨
    (i = 1 ∧ y = g ∧ z = h ∧ w = j ∧ r = k) ∨
    (j = 1 ∧ u = g ∧ v = h ∧ w = i ∧ l = k) ∨
    (k = 1 ∧ p = g ∧ q = h ∧ r = i ∧ l = j))


def step (d t : Int) := (t + d/t)/2

def gap (d : Int) : Bool :=
  let v := step d (step d (step d (step d (step d 180000))))
  let u := if d < v*v then v-1 else v
  decide (u*u < d ∧ d < (u+1)*(u+1))

def known : List (Shape × Code) := [
  (⟨22,2,2,1,1,1⟩, ⟨1,1,5,1,-3,-3,1,-3,1,1,1,1,-3,5,5⟩),
  (⟨22,2,2,1,1,1⟩, ⟨1,1,5,1,-3,-3,1,-3,1,5,1,1,-3,1,5⟩),
  (⟨21,3,2,1,1,1⟩, ⟨1,1,-3,1,1,1,1,1,5,-3,1,1,5,5,-3⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,-3,1,1,-3,-3,1,1,1,-3,5,5⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,-3,1,1,-3,1,-3,1,1,5,-3,5⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,-3,1,1,1,-7,1,1,1,1,-3,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,-3,1,1,1,-3,1,1,1,1,-7,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,-3,1,-7,1,1,1,1,1,-3,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,-3,1,-3,-3,1,1,-3,1,5,5⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,-3,1,-3,1,1,1,1,1,-7,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,-3,1,1,-3,-3,1,5,1,-3,5⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,1,-3,1,1,-3,1,1,1,5,-3⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,1,1,-3,-3,-3,1,1,1,-3,9⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,1,1,-3,-3,5,1,1,1,5,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,1,-3,-7⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,1,5,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,1,1,1,-3,-3,-3,1,1,1,5,1,1,-3⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,-3,-3,1,-3,1,1,9⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,1,1,-3,1,1,-7⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,1,1,5,1,1,1⟩),
  (⟨21,2,2,2,1,1⟩, ⟨1,1,1,1,1,-3,1,5,-3,-3,1,5,1,1,1⟩),
  (⟨20,4,2,1,1,1⟩, ⟨1,1,-3,1,-3,1,1,1,-3,-3,1,1,5,-3,-3⟩),
  (⟨20,4,2,1,1,1⟩, ⟨1,1,-3,1,-3,1,1,1,1,1,1,1,5,-3,-3⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,-7,1,-3,1⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,-7,1,1,-3⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,-3,1,-7,1⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,-3,1,1,-7⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,-7,-3,1⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,-7,1,-3⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,-3,-7,1⟩),
  (⟨20,2,2,2,2,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,-3,1,-7⟩),
  (⟨19,4,3,1,1,1⟩, ⟨1,1,-3,1,1,-3,1,1,1,-3,1,1,1,1,-3⟩),
  (⟨19,3,3,2,1,1⟩, ⟨1,1,-3,1,1,1,1,1,1,-3,1,1,1,1,-7⟩),
  (⟨18,4,3,2,1,1⟩, ⟨1,1,-3,1,1,1,1,-3,1,1,1,1,1,-3,5⟩),
  (⟨16,5,3,3,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,-3,1,1,1,-3,1,5⟩),
  (⟨16,5,3,3,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,-3,1,1,1,-3,5⟩),
  (⟨16,5,3,3,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,1,1,1,1,1,5⟩),
  (⟨16,4,4,3,1,1⟩, ⟨1,1,1,1,-3,1,1,-3,1,1,1,1,-3,1,-3⟩),
  (⟨16,4,4,3,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,1,1,1,-3,1,-3⟩),
  (⟨15,6,3,3,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,1,1,1,-3,1,-3⟩),
  (⟨15,6,3,3,1,1⟩, ⟨1,1,1,1,1,-3,1,-3,1,1,1,1,1,-3,-3⟩)]

def leaf (s : Shape) (x y z u v w p q r l g h i j k : Int) : Bool :=
  let d := D6 s x y z u v w p q r l g h i j k
  decide (d < target s) || gap (28 * (d / weight s)) || panel6 s x y z u v w p q r l g h i j k ||
  duplicates x y z u v w p q r l g h i j k || decide ((s,⟨x,y,z,u,v,w,p,q,r,l,g,h,i,j,k⟩) ∈ known)

def level5 (s : Shape) (x y z u v w p q r l : Int) : Bool :=
  panel5 s x y z u v w p q r l ||
  decide (D5 s x y z u v w p q r l * diag s.f < target s) ||
  (rangeFor s s.a s.f s.b s.c s.d s.e).all fun g =>
  decide (s.e = s.f ∧ g < p) ||
  decide (D5 s x y z u v w p q r l * D2_5 s g < diag s.a * target s) ||
  (rangeFor s s.b s.f s.a s.c s.d s.e).all fun h =>
  decide (s.e = s.f ∧ p = g ∧ h < q) ||
  decide (D5 s x y z u v w p q r l * D3_5 s x g h < D2 s x * target s) ||
  (rangeFor s s.c s.f s.a s.b s.d s.e).all fun i =>
  decide (s.e = s.f ∧ p = g ∧ q = h ∧ i < r) ||
  decide (D5 s x y z u v w p q r l * D4_5 s x y z g h i < D3 s x y z * target s) ||
  (rangeFor s s.d s.f s.a s.b s.c s.e).all fun j =>
  decide (s.e = s.f ∧ p = g ∧ q = h ∧ r = i ∧ j < l) ||
  decide (D5 s x y z u v w p q r l * D5_5 s x y z u v w g h i j < D4 s x y z u v w * target s) ||
  (rangeFor s s.e s.f s.a s.b s.c s.d).all fun k =>
    leaf s x y z u v w p q r l g h i j k

def level4 (s : Shape) (x y z u v w : Int) : Bool :=
  panel4 s x y z u v w ||
  decide (D4 s x y z u v w * diag s.e * diag s.f < target s) ||
  (rangeFor s s.a s.e s.b s.c s.d s.f).all fun p =>
  decide (s.d = s.e ∧ p < u) ||
  decide (D4 s x y z u v w * D2_4 s p * diag s.f < diag s.a * target s) ||
  (rangeFor s s.b s.e s.a s.c s.d s.f).all fun q =>
  decide (s.d = s.e ∧ u = p ∧ q < v) ||
  decide (D4 s x y z u v w * D3_4 s x p q * diag s.f < D2 s x * target s) ||
  (rangeFor s s.c s.e s.a s.b s.d s.f).all fun r =>
  decide (s.d = s.e ∧ u = p ∧ v = q ∧ r < w) ||
  decide (D4 s x y z u v w * D4_4 s x y z p q r * diag s.f < D3 s x y z * target s) ||
  (rangeFor s s.d s.e s.a s.b s.c s.f).all fun l =>
    level5 s x y z u v w p q r l

def level3 (s : Shape) (x y z : Int) : Bool :=
  panel3 s x y z ||
  decide (D3 s x y z * diag s.d * diag s.e * diag s.f < target s) ||
  (rangeFor s s.a s.d s.b s.c s.e s.f).all fun u =>
  decide (s.c = s.d ∧ u < y) ||
  decide (D3 s x y z * D2_3 s u * diag s.e * diag s.f < diag s.a * target s) ||
  (rangeFor s s.b s.d s.a s.c s.e s.f).all fun v =>
  decide (s.c = s.d ∧ y = u ∧ v < z) ||
  decide (D3 s x y z * D3_3 s x u v * diag s.e * diag s.f < D2 s x * target s) ||
  (rangeFor s s.c s.d s.a s.b s.e s.f).all fun w =>
    level4 s x y z u v w

def level2 (s : Shape) (x : Int) : Bool :=
  panel2 s x ||
  (rangeFor s s.a s.c s.b s.d s.e s.f).all fun y =>
  decide (s.b = s.c ∧ y < x) ||
  decide (D2 s x * D2_2 s y * diag s.d * diag s.e * diag s.f < diag s.a * target s) ||
  (rangeFor s s.b s.c s.a s.d s.e s.f).all fun z =>
    level3 s x y z

def level1 (s : Shape) : Bool :=
  decide (25 < s.a) ||
  (rangeFor s s.a s.b s.c s.d s.e s.f).all fun x =>
    level2 s x

end Six29.Scalar
