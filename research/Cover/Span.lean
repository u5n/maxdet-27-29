import Cover.Run

/-!
# One scan covers the two independent extensions of a common core

A table slot stores the 27 digit word and the complete determinant.
The maximum is a checked upper bound, even when the value guessed
by the generator is not attained. The arithmetic threshold for the
scan is low enough for the weaker of any two successful extensions.
-/
namespace Upper29.Cover.Ends
open Sprint

structure Register where
  size : Nat
  buckets : Nat
  base : Nat
  shifts : Nat
  addresses : Nat
  tags : Nat
  dets : Nat

def Register.slot (a : Register) (z : Nat) : Nat :=
  let j := (a.shifts >>> (16*(z%a.buckets))) &&& 65535
  let k := (z%a.base+j)%a.size
  (a.addresses >>> (16*k)) &&& 65535

def Register.word (a : Register) (i : Nat) : Nat :=
  (a.tags >>> (108*i)) &&& 324518553658426726783156020576255

def Register.val (a : Register) (i : Nat) : Nat :=
  (a.dets >>> (144*i)) &&& 22300745198530623141535718272648361505980415

def Register.hit (a : Register) (z e : Nat) : Bool :=
  let i := a.slot z
  decide (i < a.size) && (a.word i == z) && (a.val i == e)

def probe (p : Probe) (W E d q : Nat) : Bool :=
  let h := p.scale * p.coeff 27 p.index
  decide (h < 0) ||
    let z := diff (Sprint.left (expand p.bits 27) 26 d p.sum) (Sprint.right q p.sum)
    decide (h.toNat*E+W*(z*z) ≤ W*(p.scale^2).toNat)

def checkEnd (a : Register) (p : Page) (accept : Nat → Bool) (peak d q tag R : Nat) : Bool :=
  let E := R+p.floor.toNat
  let e := p.D.toNat * E / p.W.toNat
  !accept e || !(p.probes.all (fun z => probe z p.W.toNat E d q)) ||
    (decide (e ≤ peak) && a.hit tag e)

def walk (a : Gate) (halt : Nat → Nat → Nat → Nat → Bool)
    (i d q z R prev : Nat) (hold : Bool) : List Line → Bool
| [] => halt d q z R
| b :: rest =>
  let lock := (i == a.f) && a.force z
  let freeze := hold || lock
  let x := d <<< 80
  let l := Sprint.left (expand b.bits i) i x b.sum
  let h := Sprint.right q b.sum
  let m := 4*(unpack b.bits i).toNat
  let c := b.cost.toNat
  let next := fun t rem => walk a halt (i+1) (x+t) (q+t) ((z <<< 4)+t) rem t freeze rest
  (lock && !a.same z) ||
  if freeze && b.twin then
    let u := diff (l+prev*m) h
    let rem := R-c*(u*u)
    (rem == 0) || next prev rem
  else
    Sprint.choose next c R m (if b.twin then prev else 13) l h

def span (a : Gate) (reg : Register) (accept : Nat → Bool) (p : Page) (peak : Nat) : Bool :=
  decide (p.floor*peak ≤ goal*p.W) &&
  walk a (checkEnd reg p accept peak) 0 0 0 0 (29*p.W-p.floor).toNat 13 false p.lines

end Upper29.Cover.Ends
