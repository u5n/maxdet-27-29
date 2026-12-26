import Upper29.Kernel

/-!
# Sparse, lossless encoding of the Solomon-cut search

An order-r principal matrix is coded by the balanced radix-16 digits
of its deviations from 28 I + J, divided by four. Both triangles and
the diagonal are stored. Number the sites in consecutive square rings
from the bottom right to shorten codes with many leading empty rows.

An atlas only proposes a relabeling and child index for each surviving
profile. The checker verifies surjectivity and equality of the *entire*
resulting integer code. Neither collision freedom nor any arithmetic
properties of the address hints are needed.
-/
namespace Upper29.Cover

def site (x y : Nat) : Nat :=
  if x < y then y*y+x else x*x+x+y

def weight (r i j : Nat) : Int :=
  ((1 : Nat) <<< (4 * site (r-1-i) (r-1-j)) : Nat)

def width : Sparse → Nat
  | [] => 0
  | (_,z)::xs => z.natAbs + width xs

def suitable (g : Raw) (r : Nat) : Bool :=
  every r (fun i => decide (width (g.col i) ≤ 7))

def drawing (r : Nat) (g : Raw) (w : Nat → Nat → Int) : Int :=
  total (fun j => applySparse (fun i => if i < r then w i j else 0) (g.col j)) r

def key (r : Nat) (g : Raw) : Int := drawing r g (weight r)

inductive Bank
| leaf (z : Int)
| fork (even odd : Bank)

def Bank.get : Bank → Nat → Int
  | .leaf z, _ => z
  | .fork even odd, i =>
    if (i &&& 1) = 0 then even.get (i >>> 1) else odd.get (i >>> 1)

structure Layer where
  size : Nat
  items : Bank

def Layer.get (a : Layer) (i : Nat) : Int := a.items.get i

def union (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => union p j ||| (1 <<< p j)

def permutes (p : Nat → Nat) (r : Nat) :=
  union p r == (1 <<< r) - 1

def changed (r : Nat) (g : Raw) (v : Sparse) (p : Nat → Nat) : Int :=
  let a := weight (r+1)
  let w := fun i j => a (p i) (p j)
  drawing r g w + applySparse (fun i => w i r + w r i) v

def hash : Sparse → Nat
  | [] => 0
  | (i,t)::xs => ((t+8).toNat <<< (4*i)) ||| hash xs

structure Atlas where
  modulus : Nat
  slots : Nat
  routes : Nat

def Atlas.code (a : Atlas) (v : Sparse) : Nat :=
  let i := hash v % a.modulus
  let j := (a.slots >>> (16 * i)) &&& 65535
  a.routes >>> (176 * j)

def target (k : Nat) := k &&& 1048575
def perm (r k i : Nat) := ((k >>> (20 + 5*i)) &&& 31) % (r+1)

def validate (to : Layer) (r : Nat) (g : Raw) (v : Sparse) (k : Nat) : Bool :=
  let p := perm r k
  decide (target k < to.size) && permutes p (r+1) &&
  (changed r g v p == to.get (target k))

def finish (to : Layer) (r : Nat) (g : Raw) (p : Page) (a : Atlas)
    (v : Sparse) (R : Int) : Bool :=
  !(p.probes.all (fun q => q.passes r p.W (R+p.floor) v)) ||
    validate to r g v (a.code v)

def cut : Nat := 1188957517256767569920
def goal : Int := (cut:Int)^2

def links (to : Layer) (r : Nat) (g : Raw) (p : Page) (a : Atlas) : Bool :=
  traverse (finish to r g p a) 0 [] (29*p.W-p.floor) 6 p.lines

def valid (src dst : Layer) (r i : Nat) (g : Raw) (p : Page) (a : Atlas) : Bool :=
  suitable g r && (key r g == src.get i) && p.algebra g r goal &&
    links dst r g p a

end Upper29.Cover
