import Slices.Core

/-!
# Sparse certificates for the remaining rectangle exclusions

The entries of an exception matrix A are stored as three-bit digits
after adding 4. Only row order and the certificate rows are optimized.
The Gram candidate is 28 I + J + 4 A. When the nominated anchor is 29,
the equations directly concern J + 4 A; otherwise its all-zero row in A
is checked before the factor 4 is stripped off.
-/
namespace Direct

abbrev Lin := List (Nat × Nat)

structure Row where
  index : Nat
  q : Nat
  anchor : Nat
  f : Nat
  t : Nat
  forced : Bool
  digits : List Nat
  certs : List (Nat × Lin)

def total (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total g n + g n

def combo (g : Nat → Int) : Lin → Int
  | [] => 0
  | (k,x)::z => (x:Int)*g (k%29) + combo g z

namespace Row

def entry (a : Row) (i j : Nat) : Int :=
  ((((a.digits[i]?).getD 0 >>> (3*j)) &&& 7 : Nat) : Int) - 4

def basis (a : Row) (i j : Nat) : Int :=
  if a.anchor < 29 then a.entry i j else 1 + 4*a.entry i j

def target (a : Row) (i : Nat) : Nat := ((a.certs[i]?).getD (0,[])).1
def weights (a : Row) (i : Nat) : Lin := ((a.certs[i]?).getD (0,[])).2

def charge (a : Row) (i j : Nat) : Int :=
  (if i=j then 28 else 0) + (1+4*a.entry i j)

def side (a : Row) (i j : Nat) : Bool :=
  decide ((a.q : Int) ∣
    combo (fun k => a.basis k j) (a.weights i) -
      ((if i=j then 1 else 0) + (if j=0 then (a.target i : Int) else 0)))

def group (a : Row) : Bool :=
  Slices.every 29 fun i => Slices.every a.t fun j =>
    a.entry i (29-a.t+j) == a.entry i 28

def cost (a : Row) : Int :=
  total (fun i => total (fun j => ((a.charge i j).natAbs : Int)) a.f) a.f

def reject (a : Row) : Bool :=
  if a.forced then decide (28 < (a.f-1)*a.t)
  else decide (a.cost < (a.t:Int) * (a.f:Int)^2)

def ok (a : Row) : Bool :=
  decide (0 < a.f ∧ a.f < 29 ∧ 0 < a.t ∧ a.t ≤ 29 ∧
      ¬(a.q:Int) ∣ 1) &&
  (decide (29 ≤ a.anchor) || Slices.every 29 (fun j => a.entry a.anchor j == 0)) &&
  a.group && a.reject &&
  Slices.every a.f (fun i =>
    (if a.forced then a.target i == 0 else decide (¬(a.q:Int) ∣ (a.target i:Int))) &&
    Slices.every 29 (a.side i))

end Row
end Direct
