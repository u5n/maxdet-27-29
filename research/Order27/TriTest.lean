import Order27.DuoTest

/-! # Three-point search on an order-24 clustered core

First bound the largest possible conditional diagonal among columns
that do not preserve the clique structure. Then list all columns which
could occur together with two such best diagonals. Only their pairwise
overlaps are needed. The three overlaps can be checked independently,
so the computed set is allowed to contain unrealizable patterns.
-/
namespace Order27.Tri
open Four (Box)
open Extensions (simple load)
open Forced (d z diff)
open Duo (spill)

def third : ℕ := 41263084233164281872384

structure Column where
  xs : List ℕ
  val : ℕ
  deriving DecidableEq

def val (p w : ℕ) (L ts : List ℕ) := 4*(27*z p w-Duo.diag p w L ts)

def column (p w : ℕ) (L ts : List ℕ) := Column.mk ts (val p w L ts)

def cap (p w a b : ℕ) :=
  4*(d p w*(672*p-24*w-a)-6*(4*b+4*p-2*w)^2)

def visit (p w : ℕ) (L : List ℕ) (keep : ℕ → Bool) :
    List ℕ → ℕ → ℕ → List ℕ → List Column
  | [], _, _, rev =>
    let ts := rev.reverse
    if simple L ts then []
    else
      let h := column p w L ts
      if keep h.val then [h] else []
  | r::R, a, b, rev =>
    (List.range (r+1)).flatMap fun t =>
      let aa := a + spill p r t
      let bb := b + load p r t
      if keep (cap p w aa bb) then visit p w L keep R aa bb (t::rev)
      else []

def top : List Column → ℕ
  | [] => 0
  | u::S => max u.val (top S)

def limit (p w : ℕ) := 64*third*(4*z p w)^3

def firstPass (p w : ℕ) (L : List ℕ) :=
  top (visit p w L (fun t => decide (limit p w ≤ d p w*t^3)) L 0 0 [])

def nextPass (p w best : ℕ) (L : List ℕ) :=
  visit p w L (fun t => decide (limit p w ≤ d p w*t*best^2)) L 0 0 []

def pairs : List ℕ → List ℕ → List ℕ → List (List Box)
  | r::L,x::X,y::Y =>
    (List.range (min x y+1)).flatMap fun a =>
      if x+y ≤ r+a then (pairs L X Y).map fun D => ⟨a,x-a,y-a⟩::D
      else []
  | _,_,_ => [[]]

structure Link where
  data : List Box
  edge : Bool
  plus : ℕ
  minus : ℕ

def joinLink (p w : ℕ) (L : List ℕ) (x y : Column) (D : List Box) (o : Bool) : Link :=
  let a := Duo.encoded p w L D + Duo.left o (z p w)
  let b := Duo.diag p w L x.xs + 4*Duo.diag p w L y.xs + Duo.right o (z p w)
  ⟨D,o,a-b,b-a⟩

def minor (x y : Column) (e : Link) := x.val*y.val-(e.plus+e.minus)^2

def links (p w best : ℕ) (L : List ℕ) (x y : Column) : List Link :=
  if d p w*x.val*y.val*best < limit p w then []
  else (pairs L x.xs y.xs).flatMap fun D =>
    [false,true].filterMap fun o =>
      let e := joinLink p w L x y D o
      if limit p w ≤ d p w*minor x y e*best then some e else none

def loss (x : Column) (a b c : Link) :=
  diff (x.val*c.plus+a.plus*b.minus+a.minus*b.plus)
       (x.val*c.minus+a.plus*b.plus+a.minus*b.minus)

def small (p w : ℕ) (x y u : Column) (a b c : Link) :=
  decide (d p w*minor x y a*minor x u b < x.val*limit p w + d p w*(loss x a b c)^2)

abbrev Label := List ℕ × List Box × Bool

def blocked (table : List Label) (L : List ℕ) (e : Link) :=
  decide ((L,e.data,e.edge) ∈ table)

def shape := [5,5,5,3,3,3]
def west := [0,0,0,0,0,2]
def middle := [0,0,0,0,2,0]
def east := [0,0,0,2,0,0]

def rigid (L : List ℕ) (x y u : Column) (a b c : Link) :=
  decide (L = shape ∧ x.xs = west ∧ y.xs = middle ∧ u.xs = east ∧
    a.edge = false ∧ b.edge = false ∧ c.edge = false)

def triple (table : List Label) (p w : ℕ) (L : List ℕ)
    (x y u : Column) (a b c : Link) :=
  small p w x y u a b c || rigid L x y u a b c || blocked table L a || blocked table L b || blocked table L c

def after : List Column → (Column → List Column → Bool) → Bool
  | [], _ => true
  | x::xs, f => f x (x::xs) && after xs f

def test (table : List Label) (p w best : ℕ) (L : List ℕ) (H : List Column) :=
  after H fun x Y =>
    after Y fun y U =>
      let E := links p w best L x y
      if E.isEmpty then true
      else U.all fun u =>
        if d p w*x.val*y.val*u.val < limit p w then true
        else
          let A := links p w best L x u
          if A.isEmpty then true
          else
            let B := links p w best L y u
            E.all fun a => A.all fun b => B.all fun c => triple table p w L x y u a b c

def audit (table : List Label) (L : List ℕ) :=
  let p := prodPart 6 L
  let w := partSum 6 L
  if d p w * (cap p w 0 0)^3 < limit p w then true
  else
    let best := firstPass p w L
    if best = 0 then true
    else test table p w best L (nextPass p w best L)

def survey (table : List Label) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f+1,m,r,rev =>
    if m = 0 then audit table rev.reverse
    else if r = 0 then true
    else survey table f m (r-1) rev &&
      (if r ≤ m then survey table f (m-r) r (r::rev) else true)

end Order27.Tri
