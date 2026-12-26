import Global29.LocalKernel
import Cover.Kernel

/-!
# Two simultaneous borders of a large matching

Only three integers u, P and T survive from all matched coordinates
on one border. They are the squared norm, signed sum and squared norm
of the pair sums. The mixed Schur entry is known modulo 16 a b.
No enumeration of signed matchings or of their automorphisms is needed.
-/
namespace Global29.Schur
open Upper29 Upper29.Cover

abbrev Z := List Int
def entry (v : Z) (i : Nat) := (v[i]?).getD 0
def quad (x : Int) := x*x
def toll (x : Int) := 3*x*x+x

structure View where
  E : Int
  alpha : Int
  y : Z
  deriving DecidableEq

structure Plan where
  g : Raw
  page : Page
  screen : Screen
  m : Nat
  n : Nat
  q : Nat
  a : Int
  b : Int
  t : Z
  K : List Sparse
  r : Z
  U : List Z
  lo : Int
  fuel : Nat
  peak : Int
  tops : List View

namespace Plan
def D (p : Plan) := p.page.D
def W (p : Plan) := 192*p.a*p.b
def stride (p : Plan) := 16*p.a*p.b
def target (p : Plan) := goal * p.W^2
def lft (p : Plan) (i : Nat) := p.q+2*i
def rgt (p : Plan) (i : Nat) := p.q+2*i+1
def ex (p : Plan) (i : Nat) := if i < p.q then i else i+2*p.m
def u (p : Plan) (i j : Nat) := if j < 27 then entry ((p.U[i]?).getD []) j else 0
def v (p : Plan) (i j : Nat) := p.u i j + entry p.r i * entry p.r j
def krow (p : Plan) (i : Nat) := (p.K[i]?).getD []
def k (p : Plan) (i j : Nat) := value (p.krow i) j

def geometry (p : Plan) : Bool :=
  decide (p.fuel ≤ 19 ∧ 0 < p.m ∧ p.q+2*p.m ≤ 27 ∧ p.m+p.m+p.n = 27 ∧
    0 < p.a ∧ 0 < p.b ∧ 0 < p.lo ∧ 26105 ≤ p.lo ∧
    p.lo*p.W ≤ 1000*p.peak ∧ p.lo*p.peak*p.D ≤ 1000*goal*p.W ∧
    (28076^2-8000^2)*p.D ≤ 1000000*goal ∧
    ((29000-p.lo)*2268 ≤ 972000 + 288000*((p.fuel:Int)+1) ∨ 26941 ≤ p.lo ∧ 11 ≤ p.fuel) ∧
    1000*p.W ≤ 28076*p.u p.q p.q) &&
  (48*p.a * (total (entry p.r) 27 + 48*p.a) == p.W) &&
  (every 27 fun i =>
    let s := total (p.u i) 27
    (s == 48*p.a * entry p.r i) &&
    decide (total (fun j => ((p.g.cell i j - 1).natAbs : Int)) 27 ≤ 36) &&
    every 27 (fun j =>
      (p.u i j == p.u j i) &&
      (p.g.cross (p.u i) s j == if i=j then p.W else 0))) &&
  (every p.m fun i =>
    (entry p.r (p.lft i) == 2*p.a) && (entry p.r (p.rgt i) == 2*p.a) &&
    (every p.m fun j =>
      (p.v (p.lft i) (p.lft j) == if i=j then 7*p.a*p.b else 0) &&
      (p.v (p.lft i) (p.rgt j) == if i=j then p.a*p.b else 0) &&
      (p.v (p.rgt i) (p.lft j) == if i=j then p.a*p.b else 0) &&
      (p.v (p.rgt i) (p.rgt j) == if i=j then 7*p.a*p.b else 0)) &&
    every p.n (fun j =>
      (p.v (p.lft i) (p.ex j) == 0) && (p.v (p.rgt i) (p.ex j) == 0))) &&
  every p.n (fun i =>
    (entry p.r (p.ex i) == 48 * entry p.t i) &&
    every p.n (fun j => p.v (p.ex i) (p.ex j) == 192*p.b*p.k i j))

def ky (p : Plan) (y : Z) (i : Nat) : Int :=
  applySparse (fun j => if j < p.n then entry y j else 0) (p.krow i)

def dot (p : Plan) (x y : Z) := total (fun i => entry x i * p.ky y i) p.n
def lin (p : Plan) (y : Z) := total (fun i => entry p.t i * entry y i) p.n

def out (p : Plan) (x : View) (i : Nat) : Int :=
  768*p.b*p.ky x.y i + 384*x.alpha*entry p.t i

def viable (p : Plan) (x : View) : Bool :=
  (p.screen.allow ((p.D*x.E).toNat / p.W.toNat)) &&
  every p.n (fun i =>
    decide (p.u (p.ex i) (p.ex i)*x.E + quad (p.out x i) ≤ quad p.W))

def residue (p : Plan) (x y : View) :=
  64*x.alpha*y.alpha - 3072*p.b*p.dot x.y y.y

def mask : Nat := 12337925766874303876000583143494390993435

def free (Q N : Nat) : Bool :=
  let z := N/Q
  (N%Q != 0) || !mask.testBit (z%143) || !possibleSquare z

def climb (N T D Q gap start : Nat) : Nat → Bool
  | 0 => decide (N ≤ T + D*start*start)
  | k+1 =>
    let R := N - D*start*start
    decide (R ≤ T) || (free Q R && climb N T D Q gap (start+gap) k)

def refuse (p : Plan) (x y : View) : Bool :=
  decide (y.E < x.E) || decide (p.D * x.E * y.E ≤ p.target) ||
  let z := (p.residue x y % p.stride).toNat
  let gap := p.stride.toNat
  let f := climb (p.D*x.E*y.E).toNat p.target.toNat p.D.toNat (quad p.W).toNat gap
  (f z 97 && f (gap-z) 97)

def approve (p : Plan) (x : View) : Bool :=
  decide (x.E ≤ p.peak) &&
    (decide (p.D*x.E*p.peak ≤ p.target) ||
      ((decide (p.D*x.E*x.E ≤ p.target) || decide (x ∈ p.tops)) &&
        p.tops.all (p.refuse x)))

def test (p : Plan) (x : View) : Bool :=
  decide (1000*x.E ≤ p.lo*p.W) || decide (28076*p.W < 1000*x.E) ||
  !p.viable x || p.approve x

def view (p : Plan) (y : Z) (P Q : Int) : View :=
  let alpha := (6*p.a - 24*p.lin y) - p.a*P
  let e := (28*p.W - 3072*p.b*p.dot y y) + 64*quad alpha - p.stride*Q
  ⟨e,alpha,y⟩

def moments (p : Plan) (y : Z) (h : Nat) : Bool :=
  every (h/2+1) fun u =>
    every (min u (h/2-u)+1) fun j =>
      let P := 2*(j:Int)-u
      every ((2*u-P.natAbs)/2+1) fun k =>
        p.test (p.view y P (6*(u:Int)+(P.natAbs+2*k:Nat)))

def walk (p : Plan) (y : Z) (h : Nat) : Nat → Bool
  | 0 => p.moments y h
  | n+1 => ([-2,-1,0,1,2] : Z).all (fun x =>
      decide ((h:Int) < toll x) || p.walk (x::y) (h-(toll x).toNat) n)

def done (p : Plan) : Bool := p.walk [] p.fuel p.n

def legal (p : Plan) (z : Int) : Bool :=
  suitable p.g 27 && (key 27 p.g == z) && p.page.algebra p.g 27 goal &&
  p.screen.check p.page && p.geometry

end Plan
end Global29.Schur
