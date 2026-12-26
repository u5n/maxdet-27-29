import Six29.Kernel

/-!
# A four-dimensional search with repeated profiles

A three-dimensional pivot is extended by an unused identity coordinate.
The determinant of the compressed state is tested with signed integer
arithmetic, so the pivot need not be positive definite. The suffix rule
allows equal profiles and imposes no independence on unselected rows.
-/
namespace Pivot.Scalar

structure Vec where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int

def det (M : Mat) := Six29.Scalar.delta4 M.a M.b M.c M.d M.x M.y M.z M.u M.v M.w

def add (M : Mat) (t : Int) (p : Vec) : Mat :=
  ⟨M.a+t*p.a*p.a,M.b+t*p.b*p.b,M.c+t*p.c*p.c,M.d+t*p.d*p.d,
   M.x+t*p.a*p.b,M.y+t*p.a*p.c,M.z+t*p.b*p.c,
   M.u+t*p.a*p.d,M.v+t*p.b*p.d,M.w+t*p.c*p.d⟩

def scale (M : Mat) : Mat :=
  ⟨28*M.a,28*M.b,28*M.c,28*M.d,28*M.x,28*M.y,28*M.z,28*M.u,28*M.v,28*M.w⟩

def r0 (D : Mat) : Vec := ⟨D.a,D.x,D.y,D.u⟩
def r1 (D : Mat) : Vec := ⟨D.x,D.b,D.z,D.v⟩
def r2 (D : Mat) : Vec := ⟨D.y,D.z,D.c,D.w⟩
def r3 (D : Mat) : Vec := ⟨D.u,D.v,D.w,D.d⟩

def seed (D : Mat) (small : Bool) :=
  let M := add (add (add (scale D) 21 (r0 D)) 1 (r1 D)) 1 (r2 D)
  if small then M else add M 1 (r3 D)

def start (D : Mat) (small : Bool) :=
  if small then [r0 D,r1 D,r2 D] else [r0 D,r1 D,r2 D,r3 D]

def first : List Int := [-3,1]
def alphabet : List Int := [-11,-7,-3,1,5,9,13]

def profiles (small : Bool) : List Vec := first.flatMap fun a =>
    alphabet.flatMap fun b => alphabet.flatMap fun c =>
      (if small then [0] else alphabet).map fun d => ⟨a,b,c,d⟩

def high (q : Int) (M : Mat) (k : Nat) : Bool :=
  decide (26214400*q*q*196^k ≤ 28*det M*q*200^k)

def hit (q : Int) (M : Mat) : Bool :=
  let d := det M
  decide (d = q*448*46*46 ∨ d = q*448*47*47 ∨ d = q*448*48*48)

def pool (D : Mat) (small : Bool) := (profiles small).filter fun p =>
  decide (det (add D (-1) p) = 0) &&
    high (det D) (add (seed D small) 1 p) (if small then 5 else 4)

def count : List Vec → Nat
  | [] => 0
  | p::ps => if p ∈ ps then count ps else count ps + 1

def suffix (test : Vec → List Vec → Bool) : List Vec → Bool
  | [] => true
  | p::ps => test p (p::ps) && suffix test ps

def run (q : Int) : Nat → Mat → List Vec → List Vec → Bool
  | 0, M, seen, _ => !hit q M || decide (count seen ≤ 6)
  | k+1, M, seen, candidates =>
    suffix (fun p tail =>
      let N := add M 1 p
      !high q N k || run q k N (p::seen) tail) candidates

def test (small : Bool) (D : Mat) : Bool :=
  let k := if small then 6 else 5
  decide (det D = 0) || !high (det D) (seed D small) k ||
    run (det D) k (seed D small) (start D small) (pool D small)

def three (x y z : Int) := test true ⟨1,1,1,1,x,y,z,0,0,0⟩

def four (x y z u v w : Int) := test false ⟨1,1,1,1,x,y,z,u,v,w⟩

def line (x y z u v : Int) := alphabet.all fun w => four x y z u v w

end Pivot.Scalar
