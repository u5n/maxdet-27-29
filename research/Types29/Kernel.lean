import Init

/-!
# Integer arithmetic for the five-class generation

The diagonal entries are the norms of sums of rows in each class.
The determinant formulas expand a symmetric border by its last row
and column. All filters are connected to the matrix problem in the
companion proofs.
-/
namespace Types29.Scalar
set_option synthInstance.maxSize 8192

structure Shape where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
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
  deriving DecidableEq

def outside : List Int := [-27,-23,-19,-15,-11,-7,-3,1,5,9,13,17,21,25]

def diag (a : Int) := a*(28+a)
def weight (s : Shape) := s.a*s.b*s.c*s.d*s.e
def target (s : Shape) := 26214400 * weight s
def pair (a b x : Int) := diag a*diag b - (a*b*x)*(a*b*x)
def rangeFor (s : Shape) (a b c d e : Int) : List Int := outside.filter fun x =>
  decide (target s ≤ pair a b x * diag c * diag d * diag e)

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

def D3 (s : Shape) (x y z : Int) :=
  delta3 (diag s.a) (diag s.b) (diag s.c)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)

def D4 (s : Shape) (x y z u v w : Int) :=
  delta4 (diag s.a) (diag s.b) (diag s.c) (diag s.d)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.d*u) (s.b*s.d*v) (s.c*s.d*w)

def D5 (s : Shape) (x y z u v w p q r l : Int) :=
  delta5 (diag s.a) (diag s.b) (diag s.c) (diag s.d) (diag s.e)
    (s.a*s.b*x)
    (s.a*s.c*y) (s.b*s.c*z)
    (s.a*s.d*u) (s.b*s.d*v) (s.c*s.d*w)
    (s.a*s.e*p) (s.b*s.e*q) (s.c*s.e*r) (s.d*s.e*l)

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


def step (d t : Int) := (t + d/t)/2

/-- An estimate only supplies a candidate interval. The strict
inequalities are what certify the absence of a square. -/
def gap (d : Int) : Bool :=
  let u := step d (step d (step d (step d (step d 6400))))
  decide (u*u < d ∧ d < (u+1)*(u+1))

def s320 : Shape := ⟨18,4,3,3,1⟩
def s323 : Shape := ⟨19,4,3,2,1⟩
def s328 : Shape := ⟨16,5,4,3,1⟩
def s335 : Shape := ⟨19,4,3,2,1⟩
def c320 : Code := ⟨1,1,1,1,1,5,1,-3,1,1⟩
def c323 : Code := ⟨1,1,-3,1,1,-3,1,1,1,-3⟩
def c328 : Code := ⟨1,1,1,1,1,-3,1,-3,1,1⟩
def c335 : Code := ⟨1,1,-3,1,1,1,1,1,1,-3⟩

def Known (s : Shape) (k : Code) :=
  (s = s320 ∧ k = c320) ∨ (s = s323 ∧ k = c323) ∨
  (s = s328 ∧ k = c328) ∨ (s = s335 ∧ k = c335)

instance (s : Shape) (k : Code) : Decidable (Known s k) := by
  unfold Known
  infer_instance

def leaf (s : Shape) (x y z u v w p q r l : Int) : Bool :=
  let d := D5 s x y z u v w p q r l
  decide (d < target s) || gap (d / weight s) || panel5 s x y z u v w p q r l ||
    decide (Known s ⟨x,y,z,u,v,w,p,q,r,l⟩)

def level4 (s : Shape) (x y z u v w : Int) : Bool :=
  panel4 s x y z u v w ||
  decide (D4 s x y z u v w * diag s.e < target s) ||
  (rangeFor s s.a s.e s.b s.c s.d).all fun p =>
  (rangeFor s s.b s.e s.a s.c s.d).all fun q =>
  (rangeFor s s.c s.e s.a s.b s.d).all fun r =>
  (rangeFor s s.d s.e s.a s.b s.c).all fun l =>
    leaf s x y z u v w p q r l

def level3 (s : Shape) (x y z : Int) : Bool :=
  panel3 s x y z ||
  decide (D3 s x y z * diag s.d * diag s.e < target s) ||
  (rangeFor s s.a s.d s.b s.c s.e).all fun u =>
  (rangeFor s s.b s.d s.a s.c s.e).all fun v =>
  (rangeFor s s.c s.d s.a s.b s.e).all fun w =>
    level4 s x y z u v w

def level2 (s : Shape) (x : Int) : Bool :=
  panel2 s x ||
  (rangeFor s s.a s.c s.b s.d s.e).all fun y =>
  (rangeFor s s.b s.c s.a s.d s.e).all fun z =>
    level3 s x y z

def level1 (s : Shape) : Bool :=
  decide (25 < s.a) ||
  (rangeFor s s.a s.b s.c s.d s.e).all fun x =>
    level2 s x

end Types29.Scalar
