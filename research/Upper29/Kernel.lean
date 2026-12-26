import Init

/-!
# Finitely checkable one-point generation

A sparse vector is a list of weighted coordinates, possibly repeated.
The only packing is fixed-width signed 64-bit elimination coefficients
and unsigned 5-bit entries of change-of-order maps. No range assumptions
on generated data are needed to use the checker.
-/
namespace Upper29

abbrev Sparse := List (Nat × Int)

def applySparse (f : Nat → Int) : Sparse → Int
  | [] => 0
  | (j,t) :: rest => t * f j + applySparse f rest

def value (v : Sparse) (i : Nat) := applySparse (fun k => if i=k then 1 else 0) v

def update (i : Nat) (t : Int) (v : Sparse) : Sparse :=
  if t=0 then v else (i,t)::v

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def product (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n+1 => product f n * f n

def every (n : Nat) (p : Nat → Bool) := (List.range n).all p

structure Raw where
  cols : List Sparse

namespace Raw

def col (g : Raw) (j : Nat) : Sparse := (g.cols[j]?).getD []

def cell (g : Raw) (i j : Nat) : Int :=
  1 + 4 * value (g.col j) i + if i=j then 28 else 0

def cross (g : Raw) (u : Nat → Int) (sum : Int) (j : Nat) : Int :=
  sum + 4 * applySparse u (g.col j) + 28 * u j

end Raw

def unpack (n i : Nat) : Int :=
  (((n >>> (64*i)) &&& 18446744073709551615 : Nat) : Int) - 9223372036854775808

structure Line where
  bits : Nat
  sum : Int
  pivot : Int
  cost : Int
  twin : Bool

namespace Line

def coeff (a : Line) (i k : Nat) : Int := if k ≤ i then unpack a.bits k else 0

def ok (a : Line) (g : Raw) (W : Int) (i : Nat) : Bool :=
  let u := a.coeff i
  decide (0 < a.cost ∧ 0 < u i ∧ a.pivot * u i * a.cost = W) &&
  (a.sum == total u (i+1)) &&
  (g.cross u a.sum i == a.pivot) &&
  every i (fun j => g.cross u a.sum j == 0) &&
  (!a.twin || (decide (0 < i) && (g.col (i-1) == g.col i)))

end Line

structure Probe where
  index : Nat
  bits : Nat
  sum : Int
  scale : Int

namespace Probe

def coeff (p : Probe) (r k : Nat) := if k < r then unpack p.bits k else 0

def ok (p : Probe) (g : Raw) (r : Nat) : Bool :=
  let u := p.coeff r
  decide (p.index < r) &&
  (p.sum == total u r) &&
  every r (fun j => g.cross u p.sum j == (if p.index=j then p.scale else 0))

def passes (p : Probe) (r : Nat) (W E : Int) (v : Sparse) : Bool :=
  let u := p.coeff r
  let y := p.sum + 4 * applySparse u v
  decide (p.scale * u p.index * E + W * y^2 ≤ W * p.scale^2)

end Probe

structure Edge where
  profile : Sparse
  order : Nat
  target : Raw

namespace Edge

def toRow (e : Edge) (r i : Nat) := ((e.order >>> (5*i)) &&& 31) % (r+1)

def attached (e : Edge) (g : Raw) (r i j : Nat) :=
  if i=r then (if j=r then 29 else 1 + 4 * value e.profile j)
  else if j=r then 1 + 4 * value e.profile i else g.cell i j

def ok (e : Edge) (g : Raw) (r : Nat) : Bool :=
  every (r+1) fun i => every (r+1) fun j =>
    e.target.cell (e.toRow r i) (e.toRow r j) == e.attached g r i j

end Edge

/-- A positive answer means we did *not* find an open consecutive-square gap.
The iteration need not converge to prove the safety of this test. -/
def improve (D : Nat) (z : Nat) := (z + D/z)/2

def possibleSquare (D : Nat) : Bool :=
  let f := improve D
  let z := f (f (f (f (f 1280000000000000000000))))
  !(decide (z*z < D) && decide (D < (z+1)*(z+1)))

/-- Walk away from zero along one ray. The argument b is the signed
linear form, signed so that each new choice increases it by u. -/
def ray (next : Int → Int → Bool) (u c R hi d : Int) (t b : Int) : Nat → Bool
  | 0 => true
  | n+1 =>
    let rem := R - c * b^2
    (decide (rem ≤ 0) && decide (0 ≤ b)) ||
    ((decide (rem ≤ 0) || decide (hi < t) || next t rem) &&
      ray next u c R hi d (t+d) (b+u) n)

def choose (next : Int → Int → Bool) (u c R hi z : Int) : Bool :=
  ray next u c R hi 1 0 z 7 && ray next u c R hi (-1) (-1) (u-z) 7

def traverse (finish : Sparse → Int → Bool) (i : Nat) (v : Sparse) (R : Int)
    (prev : Int) : List Line → Bool
  | [] => finish v R
  | a :: rest =>
    let z := a.sum + 4 * applySparse (unpack a.bits) v
    let u := 4 * unpack a.bits i
    let hi := if a.twin then prev else 6
    choose (fun t rem => traverse finish (i+1) (update i t v) rem t rest)
      u a.cost R hi z

structure Page where
  D : Int
  W : Int
  floor : Int
  lines : List Line
  probes : List Probe

namespace Page

def row (p : Page) (i : Nat) : Line :=
  (p.lines[i]?).getD ⟨0,0,0,0,false⟩

def determinant (p : Page) (r : Nat) : Bool :=
  p.D * product (fun i => unpack (p.row i).bits i) r ==
    product (fun i => (p.row i).pivot) r

def algebra (p : Page) (g : Raw) (r : Nat) (T : Int) : Bool :=
  decide (r < 29 ∧ 0 < p.W ∧ 0 ≤ p.floor ∧
    p.D * p.floor^(28-r+1) ≤ T * p.W^(28-r+1)) &&
  (p.lines.length == r) &&
  p.determinant r &&
  every r (fun i => (p.row i).ok g p.W i) &&
  p.probes.all (fun q => q.ok g r)

def finish (p : Page) (es : List Edge) (r : Nat) (v : Sparse) (R : Int) : Bool :=
  let E := R+p.floor
  (decide (r=28) && !possibleSquare ((p.D*E).toNat / p.W.toNat)) ||
    !(p.probes.all (fun q => q.passes r p.W E v)) ||
    es.any (fun e => v == e.profile)

def cover (p : Page) (es : List Edge) (r : Nat) :=
  traverse (p.finish es r) 0 [] (29*p.W - p.floor) 6 p.lines

def checked (p : Page) (es : List Edge) (g : Raw) (r : Nat) (T : Int) : Bool :=
  p.algebra g r T && es.all (fun e => e.ok g r) && p.cover es r

end Page
end Upper29
