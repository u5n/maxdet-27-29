import Init

/-!
# Scalar checks for the four-dimensional complement

Three coordinates are halved Hadamard products. The fourth comes from
the sum of the 25 panel rows minus 53 times the constant column.
-/
namespace Panel25

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def V.ip (x y : V) : Int := 212*(x.a*y.a+x.b*y.b+x.c*y.c)+x.d*y.d
def V.N (x : V) := x.ip x
def V.neg (x : V) : V := ⟨-x.a,-x.b,-x.c,-x.d⟩
def V.swap (x : V) : V := ⟨x.a,x.c,x.b,x.d⟩

def det3 (x y z : V) :=
  x.a*(y.b*z.c-y.c*z.b) - x.b*(y.a*z.c-y.c*z.a) + x.c*(y.a*z.b-y.b*z.a)

def vol4 (x y z w : V) :=
  det3 x y z * w.d - det3 x y w * z.d + det3 x z w * y.d - det3 y z w * x.d

def area (x y : V) := x.N*y.N-x.ip y*x.ip y
def mass (x y z : V) :=
  area x y*z.N - x.N*(y.ip z)^2 - y.N*(x.ip z)^2 + 2*x.ip y*x.ip z*y.ip z

def limit : Int := 501760
def target : Int := limit^2*212^3

namespace Box

def X (m : Int) : V := ⟨13,-1,-1,78-4*m⟩
def Y (m : Int) : V := ⟨-1,13,-1,78-4*m⟩
def Z (m : Int) : V := ⟨-1,-1,13,78-4*m⟩
def E : V := ⟨1,1,13,34⟩
def F : V := ⟨-2,-2,12,72⟩

def energy (a b c : Int) := 196-a*a-b*b-c*c

def allowed (a b c : Int) : Bool :=
  decide (a%2=b%2 ∧ b%2=c%2 ∧ a.natAbs+b.natAbs≤14 ∧
    a.natAbs+c.natAbs≤14 ∧ b.natAbs+c.natAbs≤14 ∧ 25*(a%2)≤energy a b c)

def global (p e : Int) : Int :=
  if p=0 then 28+2*min (e/2) ((e+200)/6) else 28+2*min ((e+75)/4) ((e+375)/8)

def localCap (m p e u : Int) : Int :=
  if e=25 then
    if u.natAbs ≤ 25 then 28+2*u+4*min m (25-m-u) else 0
  else
    if p=0 then 28+2*u+4*((e+24*m-2*u)/12)
    else 28+2*u+4*((e+12*m+75-4*u)/12)

def cap (m a b c : Int) : Int :=
  let e := energy a b c
  let p := a%2
  let u := a+b+c
  max 0 (min (global p e) (max (localCap m p e (u-14)) (localCap m p e (u+14))))

def corner (m a b c : Int) : V := ⟨a,b,c,cap m a b c⟩

def small (a b c : Int) :=
  decide (a.natAbs < 14 ∧ b.natAbs < 14 ∧ c.natAbs < 14)

def basic (a b c : Int) : Bool :=
  let x : V := ⟨a,b,c,global (a%2) (energy a b c)⟩
  decide (x.N ≤ 39326 ∨ a.natAbs=13 ∨ b.natAbs=13 ∨ c.natAbs=13)

def stage2 (m : Int) (w : V) : Bool :=
  decide (area (X m) w ≤ 26*1484*(X m).N ∨ w=Y m ∨ w=Z m)

def stage3 (m : Int) (w : V) : Bool :=
  decide (mass (X m) (Y m) w ^ 2 < target*area (X m) (Y m) ∨
    w=Z m ∨ (m=1 ∧ (w=E ∨ w=F)))

def stage4 (m : Int) (w : V) : Bool :=
  decide ((vol4 (X m) (Y m) (Z m) w).natAbs < limit.toNat ∧
    (m≠1 ∨ ((vol4 (X m) (Y m) E w).natAbs < limit.toNat ∧
      (vol4 (X m) (Y m) F w).natAbs < limit.toNat)))

def modes : List Int := [1,2,3,4,5]

def cell (a b c : Int) : Bool :=
  if allowed a b c && small a b c then basic a b c && modes.all fun m =>
    let w := corner m a b c
    stage2 m w && stage3 m w && stage4 m w
  else true

def axis : List Int := [-13,-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def test (a : Int) : Bool := axis.all fun b => axis.all fun c => cell a b c

end Box
end Panel25
