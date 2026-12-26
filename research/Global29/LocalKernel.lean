import Upper29.Kernel

/-!
# Local tests on the determinant of a 28-row extension

The input e to allow is the *unscaled* positive principal determinant.
All skips divide by squares and fail open in case of nondivisibility.
A proposed mask may keep extra residue classes. The checked implication
only excludes classes forbidden by the four-valued local invariant.
-/
namespace Global29
open Upper29

structure Valve where
  prime : Nat
  jump : Nat
  evenMask : Nat
  oddMask : Nat

structure Screen where
  root : Nat
  filters : List Valve

namespace Valve

def modulus (p : Nat) := if p = 2 then 8 else p

def scan (p e a b : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    if e % p = 0 then scan p (e/p) b a fuel
    else a.testBit (e % modulus p)

def allow (v : Valve) (e : Nat) : Bool :=
  if v.jump = 1 then scan v.prime e v.evenMask v.oddMask 10
  else
    let z := v.jump * v.jump
    if e % z = 0 then scan v.prime (e/z) v.evenMask v.oddMask 10
    else true

def bits : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 5 => 12
  | 7 => 104
  | 11 => 1476
  | 13 => 2532
  | 17 => 23784
  | 19 => 324876
  | 23 => 8047776
  | 29 => 204397836
  | 31 => 1843574856
  | 37 => 41370444132
  | 41 => 328519579848
  | 43 => 5117392458156
  | 47 => 136111353015328
  | _ => 0

def known (p : Nat) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].contains p

/-- A zero unit denotes an unfinished valuation. -/
def peel (p n : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | fuel+1 =>
    if n % p = 0 then
      let x := peel p (n/p) fuel
      (x.1+1,x.2)
    else (0,n)

def score (p k u : Nat) : Nat :=
  let r := u % modulus p
  if p=2 then
    (r/2 + if k%2=1 ∧ (r=3 ∨ r=5) then 2 else 0)%4
  else if k%2=1 then
    if p%4=3 then (if (bits p).testBit r then 3 else 1)
    else (if (bits p).testBit r then 2 else 0)
  else 0

def tag (p n : Nat) : Nat :=
  let x := peel p n 160
  if x.2=0 then 1000 else score p x.1 x.2

def marks (p W : Nat) : List Line → Nat
  | [] => 0
  | x::xs => tag p (W / x.cost.toNat) + marks p W xs

def admits (v : Valve) (m d u k r : Nat) : Bool :=
  (if k=0 then v.evenMask else v.oddMask).testBit r ||
    ((m + score v.prime (d+k) (u*r) + score v.prime k r)%4 != 0)

def check (v : Valve) (p : Page) : Bool :=
  let x := peel v.prime p.D.toNat 160
  let m := marks v.prime p.W.toNat p.lines
  known v.prime && (x.2 != 0) && (decide (m < 1000)) &&
    every (modulus v.prime) (fun r =>
      (r % v.prime == 0) ||
        (v.admits m x.1 x.2 0 r && v.admits m x.1 x.2 1 r))

end Valve

namespace Screen

def check (s : Screen) (p : Page) : Bool := s.filters.all (fun v => v.check p)

def allow (s : Screen) (e : Nat) : Bool :=
  let a := s.root * s.root
  if e % a = 0 then s.filters.all (fun v => v.allow (e/a)) else true

end Screen
end Global29
