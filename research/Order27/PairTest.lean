import Order27.TriTest

/-! # The square condition at the third frontier, with two columns

The same single-column sieve works for two columns on an order-25
clustered block. We need only consider columns which individually fail
to extend the clustering. The principal one-deletion theorem covers the
other cases. -/
namespace Order27.PairBound
open Tri (Column Label Link third visit cap pairs minor joinLink)
open Forced (d z)

def scale (p w : ℕ) := 16*(4*z p w)^2
def threshold (p w : ℕ) := scale p w * third

def peak (p w : ℕ) (L : List ℕ) :=
  Tri.top (visit p w L (fun t => decide (threshold p w ≤ d p w*t^2)) L 0 0 [])

def viable (p w m : ℕ) (L : List ℕ) :=
  visit p w L (fun t => decide (threshold p w ≤ d p w*t*m)) L 0 0 []

def check (table : List Label) (p w : ℕ) (L : List ℕ) (x y : Column) (a : Link) :=
  let n := d p w * minor x y a
  if n < threshold p w then true
  else
    let q := n / scale p w
    if q.sqrt^2 = q then Tri.blocked table L a else true

def pairTest (table : List Label) (p w : ℕ) (L : List ℕ) (x y : Column) :=
  if d p w*x.val*y.val < threshold p w then true
  else
    (pairs L x.xs y.xs).all fun D =>
      check table p w L x y (joinLink p w L x y D false) &&
      check table p w L x y (joinLink p w L x y D true)

def scan (table : List Label) (p w : ℕ) (L : List ℕ) (H : List Column) :=
  H.all fun x => H.all fun y => pairTest table p w L x y

def audit (table : List Label) (L : List ℕ) :=
  let p := prodPart 6 L
  let w := partSum 6 L
  if d p w * (cap p w 0 0)^2 < threshold p w then true
  else
    let m := peak p w L
    if m = 0 then true
    else scan table p w L (viable p w m L)

def survey (table : List Label) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f+1,m,r,rev =>
    if m = 0 then audit table rev.reverse
    else if r = 0 then true
    else survey table f m (r-1) rev &&
      (if r ≤ m then survey table f (m-r) r (r::rev) else true)

end Order27.PairBound
