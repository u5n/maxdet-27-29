import Cover.Ticket
import Cover.TrimKernel

/-!
# Natural-number primitives for scanning the last two columns

The inner loops here run in the Lean kernel, without delegating
arithmetic or the control flow to compiled code. Moving constants out
of those loops materially reduces the size of the reductions.
-/
namespace Upper29.Cover.Ends.Fast
open Sprint

def strong (radix bits y : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight bits (Nat.mod y radix)) 1) 1

def skipFast (y : Nat) : Bool :=
  let z := Nat.div y 49
  !(Nat.beq (Nat.mod y 49) 0) || !(strong 240 firstBits z) ||
    !(strong 17017 secondBits z) || between z

def run (D N T z : Nat) : Nat → Bool
  | 0 => Nat.ble N (Nat.add T (Nat.mul z z))
  | t+1 =>
    let q := Nat.sub N (Nat.mul z z)
    Nat.ble q T ||
      (skipFast (Nat.shiftRight (Nat.div q D) 56) && run D N T (Nat.add z (Nat.mul 4 D)) t)

def chase (D N T r : Nat) : Bool :=
  run D N T r 16 && run D N T (Nat.sub (Nat.mul 4 D) r) 16

def part (word : Nat) := Nat.land (Nat.mul (Nat.land word 18446744073709551615) copies) exposed
def weave (word : Nat) := Nat.add (part word) (Nat.shiftLeft (part (Nat.shiftRight word 64)) 1280)

def residual (u Q q H L word : Nat) : Nat :=
  let y := weave word
  let h := Nat.add H (Nat.mul 258254417031933722624 (Nat.mod y 1208925819614629174706175))
  let v := Nat.land (Nat.shiftRight (Nat.mul u y) 2080) 1208925819614629174706175
  let b := Nat.add L (Nat.mul 28 v)
  Nat.mul Q (Nat.mod (Nat.add h (Nat.sub q (Nat.mod b q))) q)

def plain (u Q q H L D e tags dets keep l : Nat) : Bool :=
  let word := Nat.land (Nat.shiftRight tags (Nat.mul 108 l)) 324518553658426726783156020576255
  let f := Nat.land (Nat.shiftRight dets (Nat.mul 144 l)) 22300745198530623141535718272648361505980415
  let x := residual u Q q H L word
  Nat.beq (Nat.land (Nat.shiftRight keep l) 1) 1 ||
    chase D (Nat.mul (Nat.mul 49 e) f) (Nat.mul (Nat.mul 49 goal.toNat) D) x

def single (u Q q H L D e tags dets keep start : Nat) : Nat → Bool
  | 0 => true
  | m+1 => plain u Q q H L D e tags dets keep (Nat.add start m) &&
      single u Q q H L D e tags dets keep start m

def cycle (r : Register) (a : Bar) (D e : Nat) :=
  single (expand a.bits 27) (D/a.q) (4*a.q)
    (7*(a.q+(27*a.sum).toNat)) (7*(-27*a.sum).toNat) D e r.tags r.dets
    a.keep a.start a.count

def inspect (g : Raw) (r : Register) (a : Bar) (D k : Nat) : Bool :=
  let e := r.val k
  let stop := a.start+a.count
  decide (a.start ≤ k) && ((a.start == 0) || decide (e < r.val (a.start-1))) &&
    (decide (r.size ≤ stop) || decide (e*r.val stop ≤ goal.toNat*D)) &&
    a.guard g D (r.word k) && cycle r a D e

abbrev Slot := Nat × List Ticket

def flags : List Slot → Nat
  | [] => 0
  | z::xs => (1 <<< z.1) ||| flags xs

structure Band where
  bar : Bar
  slots : List Slot

def Band.check (z : Band) (pool : List Raw) (s : Sheet) (k : Nat) : Bool :=
  inspect s.g s.reg z.bar s.page.D.toNat k &&
  (z.bar.keep == flags z.slots) &&
  z.slots.all fun t => pair s z.bar k t.1 (tickets pool t.2)

def bands (pool : List Raw) (s : Sheet) (k : Nat) : List Band → Bool
  | [] => true
  | z::zs => z.check pool s k && bands pool s (k+1) zs

def bounds (s : Sheet) (h : Nat) : Bool :=
  sorted s.reg && enough s.reg s.page.D.toNat h

def warrant (pool : List Raw) (s : Sheet) (a : Trim) (list : List Band) : Bool :=
  let next := a.next s
  a.ok s && bounds next list.length && bands pool next 0 list

end Upper29.Cover.Ends.Fast
