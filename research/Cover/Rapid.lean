import Cover.Front

/-!
# Primitive variants for reducing the tree in the kernel

The search order and all control flow are retained. Constant fields
and natural-number operations use a compact spelling to reduce the
working set of the kernel.
-/
namespace Upper29.Cover.Ends.Rapid
open Sprint

def near (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)

def next (f : Nat → Nat → Bool) (up : Bool) (c R m d y : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let rem := Nat.sub R (Nat.mul c (Nat.mul y y))
    Nat.beq rem 0 || (f d rem && next f up c R m
      (if up then Nat.add d 1 else Nat.sub d 1) (Nat.add y m) n)

def both (f : Nat → Nat → Bool) (c R m hi L H : Nat) : Bool :=
  let a := Nat.div (Nat.sub H L) m
  let k := if Nat.ble hi a then hi else a
  next f false c R m k (near (Nat.add L (Nat.mul k m)) H) (Nat.add k 1) &&
  next f true c R m (Nat.add k 1) (Nat.sub (Nat.add L (Nat.mul (Nat.add k 1) m)) H) (Nat.sub hi k)

def costL (x y i : Nat) (s : Int) :=
  Nat.add (Nat.mul 4 (Nat.land (Nat.shiftRight (Nat.mul x y) (Nat.mul 80 i))
    1208925819614629174706175)) (-27*s).toNat

def costR (q : Nat) (s : Int) :=
  Nat.add (Nat.mul 36893488147419103232 q) (27*s).toNat

def walk (a : Gate) (halt : Nat → Nat → Nat → Nat → Bool)
    (i d q z R prev : Nat) (hold : Bool) : List Line → Bool
  | [] => halt d q z R
  | b::rest =>
    let lock := Nat.beq i a.f && a.force z
    let freeze := hold || lock
    let x := Nat.shiftLeft d 80
    let l := costL (expand b.bits i) x i b.sum
    let h := costR q b.sum
    let m := Nat.mul 4 (unpack b.bits i).toNat
    let c := b.cost.toNat
    let step := fun t rem => walk a halt (Nat.add i 1) (Nat.add x t) (Nat.add q t)
      (Nat.add (Nat.shiftLeft z 4) t) rem t freeze rest
    (lock && !a.same z) ||
    if freeze && b.twin then
      let u := near (Nat.add l (Nat.mul prev m)) h
      let rem := Nat.sub R (Nat.mul c (Nat.mul u u))
      Nat.beq rem 0 || step prev rem
    else
      both step c R m (if b.twin then prev else 13) l h

def hit (a : Register) (z e : Nat) : Bool :=
  let j := Nat.land (Nat.shiftRight a.shifts (Nat.mul 16 (Nat.mod z a.buckets))) 65535
  let k := Nat.mod (Nat.add (Nat.mod z a.base) j) a.size
  let i := Nat.land (Nat.shiftRight a.addresses (Nat.mul 16 k)) 65535
  Nat.ble (Nat.add i 1) a.size &&
  Nat.beq (Nat.land (Nat.shiftRight a.tags (Nat.mul 108 i)) 324518553658426726783156020576255) z &&
  Nat.beq (Nat.land (Nat.shiftRight a.dets (Nat.mul 144 i)) 22300745198530623141535718272648361505980415) e

def finish (a : Register) (p : Page) (accept : Nat → Bool) (peak d q tag R : Nat) : Bool :=
  let E := Nat.add R p.floor.toNat
  let e := Nat.div (Nat.mul p.D.toNat E) p.W.toNat
  !accept e || !(p.probes.all (fun z => probe z p.W.toNat E d q)) ||
    (Nat.ble e peak && hit a tag e)

def ok (s : Sheet) (layer : Layer) (i : Nat) : Bool :=
  suitable s.g 27 && (key 27 s.g == layer.get i) &&
    s.page.algebra s.g 27 goal && s.a.check s.g && s.screen.check s.page &&
    (decide (s.page.floor*s.peak ≤ goal*s.page.W) &&
    walk s.a (finish s.reg s.page s.screen.allow s.peak)
      0 0 0 0 (29*s.page.W-s.page.floor).toNat 13 false s.page.lines)

end Upper29.Cover.Ends.Rapid
