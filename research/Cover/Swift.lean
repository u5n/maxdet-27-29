import Cover.Rush

/-!
# Direct recursors for the two terminal search layers

The search traverses only structurally smaller arguments. Lean's bare
recursors suffice, without generating tables of earlier recursive values.
-/
namespace Upper29.Cover.Ends.Swift
open Sprint Rapid Global29

abbrev Hit := Nat → Nat → Bool
abbrev End := Nat → Nat → Nat → Nat → Bool
abbrev State := Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool

noncomputable def beam (f : Hit) (up : Bool) (c R m d y n : Nat) : Bool :=
  Nat.rec (motive:=fun _ => Hit) (fun _ _ => true) (fun _ later d y =>
    let rem := Nat.sub R (Nat.mul c (Nat.mul y y))
    Nat.beq rem 0 || (f d rem && later (cond up (Nat.add d 1) (Nat.sub d 1)) (Nat.add y m))) n d y

noncomputable def branches (f : Hit) (c R m hi L H : Nat) : Bool :=
  let a := Nat.div (Nat.sub H L) m
  let k := cond (Nat.ble hi a) hi a
  beam f false c R m k (near (Nat.add L (Nat.mul k m)) H) (Nat.add k 1) &&
  beam f true c R m (Nat.add k 1) (Nat.sub (Nat.add L (Nat.mul (Nat.add k 1) m)) H) (Nat.sub hi k)

noncomputable def crawl (a : Gate) (halt : End) (i d q z R prev : Nat)
    (hold : Bool) (lines : List Line) : Bool :=
  List.rec (motive:=fun _ => State) (fun _ d q z R _ _ => halt d q z R)
    (fun b _ later i d q z R prev hold =>
      let lock := Nat.beq i a.f && a.force z
      let freeze := hold || lock
      let x := Nat.shiftLeft d 80
      let l := costL (expand b.bits i) x i b.sum
      let h := costR q b.sum
      let m := Nat.mul 4 (unpack b.bits i).toNat
      let c := b.cost.toNat
      let step := fun t rem => later (Nat.add i 1) (Nat.add x t) (Nat.add q t)
        (Nat.add (Nat.shiftLeft z 4) t) rem t freeze
      (lock && !a.same z) ||
      cond (freeze && b.twin)
        (let u := near (Nat.add l (Nat.mul prev m)) h
         Nat.beq (Nat.sub R (Nat.mul c (Nat.mul u u))) 0 ||
           step prev (Nat.sub R (Nat.mul c (Nat.mul u u))))
        (branches step c R m (cond b.twin prev 13) l h))
    lines i d q z R prev hold

noncomputable def scan (p e a b n : Nat) : Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => true)
    (fun _ later e a b =>
      cond (Nat.beq (Nat.mod e p) 0) (later (Nat.div e p) b a)
        (!(Nat.beq (Nat.land 1 (Nat.shiftRight a (Nat.mod e (Valve.modulus p)))) 0))) n e a b

noncomputable def check (v : Valve) (e : Nat) : Bool :=
  cond (Nat.beq v.jump 1) (scan v.prime e v.evenMask v.oddMask 10)
    (let z := Nat.mul v.jump v.jump
     !(Nat.beq (Nat.mod e z) 0) || scan v.prime (Nat.div e z) v.evenMask v.oddMask 10)

noncomputable def tests (xs : List Valve) (e : Nat) : Bool :=
  List.rec (motive:=fun _ => Bool) true (fun v _ later => check v e && later) xs

noncomputable def allow (s : Screen) (e : Nat) : Bool :=
  let a := Nat.mul s.root s.root
  !(Nat.beq (Nat.mod e a) 0) || tests s.filters (Nat.div e a)

def pro (p : Probe) (W E d q : Nat) : Bool :=
  let h := p.scale * p.coeff 27 p.index
  decide (h < 0) ||
    let z := near (costL (expand p.bits 27) d 26 p.sum) (costR q p.sum)
    Nat.ble (Nat.add (Nat.mul h.toNat E) (Nat.mul W (Nat.mul z z))) (Nat.mul W (p.scale^2).toNat)

noncomputable def probes (xs : List Probe) (W E d q : Nat) :=
  List.rec (motive:=fun _ => Bool) true (fun v _ later => pro v W E d q && later) xs

noncomputable def finish (a : Register) (p : Page) (s : Screen) (peak d q tag R : Nat) : Bool :=
  let E := Nat.add R p.floor.toNat
  let e := Nat.div (Nat.mul p.D.toNat E) p.W.toNat
  !(allow s e) || !(probes p.probes p.W.toNat E d q) || (Nat.ble e peak && hit a tag e)

noncomputable def ok (s : Sheet) (layer : Layer) (i : Nat) : Bool :=
  suitable s.g 27 && (key 27 s.g == layer.get i) &&
    s.page.algebra s.g 27 goal && s.a.check s.g && s.screen.check s.page &&
    (decide (s.page.floor*s.peak ≤ goal*s.page.W) &&
    crawl s.a (finish s.reg s.page s.screen s.peak)
      0 0 0 0 (29*s.page.W-s.page.floor).toNat 13 false s.page.lines)

end Upper29.Cover.Ends.Swift
