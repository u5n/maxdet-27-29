import Global29.ShortKernel

/-! Compatibility and dual inequalities for a 27-row complement. -/
namespace Global29.Column
open Upper29 Upper29.Cover.Ends

structure Core where
  g : Raw
  page : Page
  cl : List Nat
  sizes : List Nat
  beta : List (List Int)
  q : Nat
  sf : Nat
  square : Nat

structure Weight where
  constant : Int
  terms : List (Nat × Nat × Int)

def digit (x i : Nat) : Int :=
  (((x >>> (256*i)) &&& Short.modBase : Nat):Int)-32

def score (f : Nat → Nat → Int) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (i,j,w)::xs => w*f (i%8) (j%8) + score f xs

def cost (w : Weight) (x : Nat) :=
  w.constant + score (fun i j => digit x i * digit x j) w.terms

def estimate (x : Nat) :=
  let a := 1 <<< ((x.log2+2)/2)
  let b := updateRoot x a
  let c := updateRoot x b
  let d := updateRoot x c
  let e := updateRoot x d
  updateRoot x e

def gap (x : Nat) : Bool :=
  !quadratic firstRadix firstBits x || !quadratic secondRadix secondBits x ||
    (let t := estimate x
     decide ((t*t<x ∧ x<(t+1)*(t+1)) ∨ ((t-1)*(t-1)<x ∧ x<t*t)))

def scan (sf Q n z : Nat) : Nat → Bool
  | 0 => decide (n<z*z)
  | t+1 => decide (n<z*z) || (gap (sf*(n-z*z)) && scan sf Q n (z+Q) t)

def empty (sf Q n r : Nat) := scan sf Q n r 10 && scan sf Q n (Q-r) 10

namespace Core

def group (a : Core) (i : Nat) := (a.cl[i]?).getD 0 % 8

def size (a : Core) (i : Nat) := (a.sizes[i]?).getD 0

def B (a : Core) (i j : Nat) : Int := (((a.beta[i]?).getD [])[j]?).getD 0

def K (a : Core) (i j : Nat) : Int :=
  if j<27 then (if i=j then (a.q:Int) else 0)-a.B (a.group i) (a.group j) else 0

def coord (a : Core) (i k : Nat) : Int := if a.group k=i then 1 else 0

def moment (a : Core) (i j : Nat) : Int :=
  total (fun k => if a.group k=i then
    total (fun l => if a.group l=j then a.g.cell k l else 0) 27 else 0) 27

def weight (a : Core) (w : Weight) := 29*w.constant + score a.moment w.terms

def legal (a : Core) : Bool :=
  a.page.algebra a.g 27 0 &&
    (a.page.D == (a.sf:Int)*a.square^2) &&
    decide (0<a.q ∧ 0<a.sf ∧ 0<a.square ∧ a.size 0=1) &&
    every 8 (fun j => (total (a.coord j) 27 == (a.size j:Int)) && decide (a.size j ≤ 27)) &&
    every 27 (fun i => every 27 (fun j => a.g.cross (a.K i) (total (a.K i) 27) j ==
      if i=j then (28:Int)*a.q else 0))

def limit (a : Core) (i : Nat) := if i=0 then 0 else a.size i

def words (a : Core) : Nat → List Nat
  | 0 => [0]
  | i+1 => (a.words i).flatMap fun t => (List.range (a.limit i + 1)).map fun j =>
      t + ((32+a.size i-2*j) <<< (256*i))

def cov (a : Core) (x i : Nat) : Int :=
  total (fun k => digit x k * a.B k i) 8

def diag (a : Core) (x : Nat) : Int :=
  (a.q:Int)+total (fun i => a.cov x i * digit x i) 8

def start (a : Core) := (a.words 8).filter fun x => decide (0≤a.diag x)

def shifted (a : Core) (x i : Nat) := (a.cov x i + 34359738368).toNat

def dense (a : Core) (x : Nat) := Short.high (a.shifted x) 8

def tap8 (x y : Nat) := ((x*y) >>> 1792) &&& Short.modBase

def aligned (a : Core) (x : Nat) :=
  every 8 (fun i => decide (-34359738368 ≤ a.cov x i ∧ a.cov x i ≤ 34359738368))

def phase (a : Core) (x : Nat) :=
  ((-32*total (a.cov x) 8 -
    (a.q:Int)*(27+(Short.total x:Int))) % (4*a.q : Int)).toNat

def shift (a : Core) (y : Nat) :=
  ((((a.q:Int)-34359738368)*(Short.total y:Int)) % (4*a.q : Int)).toNat

def mixed (a : Core) (x y : Nat) :=
  (tap8 y (a.dense x) + a.phase x + a.shift y) % (4*a.q)

def away (a : Core) (x y : Nat) : Bool :=
  empty a.sf (4*a.q) ((a.diag x).toNat*(a.diag y).toNat) (a.mixed x y)

def kill (a : Core) (live : List Nat) (x : Nat) (w : Weight) :=
  a.aligned x && decide (a.weight w < cost w x) &&
    live.all (fun y => a.away x y || decide (0≤cost w y))

def prune (a : Core) : List Nat → List (Nat × Weight) → Bool
  | _, [] => true
  | live, (x,w)::rest => a.kill live x w && a.prune (live.erase x) rest

def dropList : List Nat → List (Nat × Weight) → List Nat
  | live, [] => live
  | live, (x,_)::rest => dropList (live.erase x) rest

def finish (a : Core) (live : List Nat) (w : Weight) :=
  decide (a.weight w<0) && live.all (fun x => decide (0≤cost w x))

end Core
end Global29.Column
