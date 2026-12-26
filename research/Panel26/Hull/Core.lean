import Panel26.Hull.Cells

/-!
# Integer certificates for projected signed sums

A candidate vertex need not be proved extreme. Checking one rational
combination per endpoint suffices. For the last argument of a determinant,
the support can be evaluated directly.
-/
namespace Panel26.Hull

structure Vec where
  x : Int
  y : Int
  z : Int

def zero : Vec := ⟨0,0,0⟩

def plus (v w : Vec) : Vec := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩

def minus (v w : Vec) : Vec := ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩

def scale (a : Int) (v : Vec) : Vec := ⟨a*v.x,a*v.y,a*v.z⟩

def checkEq (v w : Vec) : Bool := v.x == w.x && v.y == w.y && v.z == w.z

def dot (v w : Vec) : Int := v.x*w.x + v.y*w.y + v.z*w.z

def cross (v w : Vec) : Vec :=
  ⟨v.y*w.z - v.z*w.y, v.z*w.x - v.x*w.z, v.x*w.y - v.y*w.x⟩

def segment (d : Cell) : Vec := ⟨d.count*d.a,d.count*d.b,d.count*d.c⟩

def support (v : Vec) (L : List Cell) : Int :=
  total (fun a b c => Int.ofNat (v.x*a + v.y*b + v.z*c).natAbs) L

def grow : List Cell → Vec → List Vec
  | [], u => [u]
  | d :: t, u => grow t (plus u (segment d)) ++ grow t (minus u (segment d))

/-- Keep one orientation of each antipodal pair. -/
def endpoints : List Cell → List Vec
  | [] => [zero]
  | d :: t => grow t (segment d)

structure Mix where
  i : Nat
  j : Nat
  k : Nat
  a : Int
  b : Int
  c : Int
  denom : Int

def pick (V : List Vec) (i : Nat) : Vec := V[i]?.getD zero

def Mix.ok (V : List Vec) (u : Vec) (m : Mix) : Bool :=
  decide (0 < m.denom) &&
  decide (m.a.natAbs + m.b.natAbs + m.c.natAbs ≤ m.denom.natAbs) &&
  checkEq (scale m.denom u)
    (plus (plus (scale m.a (pick V m.i)) (scale m.b (pick V m.j))) (scale m.c (pick V m.k)))

def covers (V : List Vec) : List Vec → List Mix → Bool
  | [], [] => true
  | u :: t, m :: s => m.ok V u && covers V t s
  | _, _ => false

def pairs (L : List Cell) (N : Int) : List Vec → Bool
  | [] => true
  | u :: t => t.all (fun v => decide (support (cross u v) L ≤ N)) && pairs L N t

def verified (L : List Cell) (N : Int) (V : List Vec) (M : List Mix) : Bool :=
  decide (0 ≤ N) && covers V (endpoints L) M && pairs L N V

def Certified (L : List Cell) (r : Int) : Prop :=
  ∃ V M, verified L (315*224*r^3) V M = true

end Panel26.Hull
