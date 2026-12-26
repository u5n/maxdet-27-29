import Init

/-!
# Bit-sliced incidence certificates

The jth bit of each natural number pertains to the jth matrix of a
packet. Matrix entries use three two's-complement bits and are stored
only below the diagonal. A packet represents matrices with an active
prefix of length m, followed by 29−m isolated vertices. The first f
coordinates of the prefix form a linked set (w = 1, 3, or 5) or a
forced set (w = 0). The proof data z consist of f masks of length m
per matrix, also bit-sliced.

Reduction of the four tests below uses only ordinary natural-number
operations. No executable verifier is trusted for the implications in
the following modules.
-/
namespace Slices

abbrev Table := List (List Nat)

def read (t : Table) (i j : Nat) : Nat :=
  (((t[i]?).getD [])[j]?).getD 0

def lower (t : Table) (i j : Nat) : Nat :=
  if i = j then 0 else if j < i then read t i j else read t j i

def every (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

def xorSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => xorSum g n ^^^ g n

structure Slice where
  m : Nat
  f : Nat
  w : Nat
  width : Nat
  p : Table
  q : Table
  r : Table
  z : Table

namespace Slice

def parameters (a : Slice) : Bool := decide
  (0 < a.f ∧ a.f ≤ a.m ∧ a.m < 29 ∧
    ((a.w = 0 ∧ 28 < (a.f-1)*(29-a.m)) ∨
    ((a.w = 1 ∨ a.w = 3 ∨ a.w = 5) ∧
      29 + (a.f-1)*a.w < a.f*(29-a.m))))

def close (a : Slice) (i j : Nat) : Bool :=
  let p := lower a.p i j
  let q := lower a.q i j
  let r := lower a.r i j
  if a.w = 1 then p == 0 && q == 0 && r == 0
  else if a.w = 3 then p == q && q == r
  else q == r && (q &&& p) == q

def target (a : Slice) (i j : Nat) : Bool :=
  (i == j) ^^ (a.w != 0 && j == 0)

def cert (a : Slice) (i j : Nat) : Bool :=
  xorSum (fun k => read a.z i k &&& lower a.p k j) a.m ==
    if a.target i j then 2^a.width - 1 else 0

def ok (a : Slice) : Bool :=
  a.parameters && (a.w == 0 || every a.f (fun i => every i (a.close i))) &&
    every a.f (fun i => every a.m (a.cert i))

end Slice

end Slices
