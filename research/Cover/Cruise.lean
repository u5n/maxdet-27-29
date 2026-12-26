import Cover.Subdivide

/-!
# Direct recursors for the paired scan

Direct induction replaces course-of-values recursion for the inner
loops over progression offsets, address intervals and free permutations.
-/
namespace Upper29.Cover.Ends.Fast.Cruise
open Sprint

noncomputable def climb (D N T z n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun z => Nat.ble N (Nat.add T (Nat.mul z z)))
    (fun _ later z =>
      let q := Nat.sub N (Nat.mul z z)
      Nat.ble q T ||
        (skipFast (Nat.shiftRight (Nat.div q D) 56) && later (Nat.add z (Nat.mul 4 D)))) n z

noncomputable def scan (D N T r : Nat) : Bool :=
  climb D N T r 16 && climb D N T (Nat.sub (Nat.mul 4 D) r) 16

noncomputable def single (u Q q H L D e tags dets keep start n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun m later =>
      let l := Nat.add start m
      let word := Nat.land (Nat.shiftRight tags (Nat.mul 108 l)) 324518553658426726783156020576255
      let f := Nat.land (Nat.shiftRight dets (Nat.mul 144 l)) 22300745198530623141535718272648361505980415
      let x := residual u Q q H L word
      (Nat.beq (Nat.land (Nat.shiftRight keep l) 1) 1 ||
        scan D (Nat.mul (Nat.mul 49 e) f) (Nat.mul (Nat.mul 49 goal.toNat) D) x) && later) n

noncomputable def cycle (r : Register) (a : Bar) (D e : Nat) :=
  single (expand a.bits 27) (D/a.q) (4*a.q)
    (7*(a.q+(27*a.sum).toNat)) (7*(-27*a.sum).toNat) D e r.tags r.dets
    a.keep a.start a.count

noncomputable def inspect (g : Raw) (r : Register) (a : Bar) (D k : Nat) : Bool :=
  let e := r.val k
  let stop := a.start+a.count
  decide (a.start ≤ k) && ((a.start == 0) || decide (e < r.val (a.start-1))) &&
    (decide (r.size ≤ stop) || decide (e*r.val stop ≤ goal.toNat*D)) &&
    a.guard g D (r.word k) && cycle r a D e

noncomputable def restore (g : Raw) (x : Nat) (halt : Nat → Bool)
    (v : List Tile) (i z n : Nat) : Bool :=
  Nat.rec (motive := fun _ => List Tile → Nat → Nat → Bool)
    (fun _ _ z => halt z)
    (fun _ later v i z =>
      (options v (g.col i)).all fun d =>
        violation g x i z d ||
          later (v.erase (g.col i,d)) (Nat.add i 1) (Nat.add (Nat.shiftLeft z 4) d)) n v i z

noncomputable def pair (s : Sheet) (a : Bar) (k l : Nat) (visit : Callback) :=
  restore s.g (s.reg.word k)
    (finish s.g a s.page.D.toNat (s.reg.val k) (s.reg.val l) (s.reg.word k) visit)
    ((List.range 27).map (tile s.g (s.reg.word l))) 0 0 27

noncomputable def good (s : Sheet) (a : Bar) (bits k : Nat) (t : Slot) :=
  evenFlag bits t.1 || pair s a k t.1 (tickets pool t.2)

noncomputable def tick (s : Sheet) (bits k : Nat) (z : Band) : Bool :=
  evenFlag bits k ||
    (inspect s.g s.reg (mark z bits) s.page.D.toNat k &&
      z.slots.all (good s (mark z bits) bits k))

noncomputable def ticks (s : Sheet) (bits k : Nat) (zs : List Band) : Bool :=
  List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun z _ later k => tick s bits k z && later (Nat.add k 1)) zs k

noncomputable def segment (p : Packet) (s : Sheet) (bits k n : Nat) :=
  ticks s bits k ((p.rows.drop k).take n)

noncomputable def suffix (p : Packet) (s : Sheet) (bits k : Nat) :=
  ticks s bits k (p.rows.drop k)

noncomputable def whole (p : Packet) (s : Sheet) (bits : Nat) :=
  ticks (p.trim.next s) bits 0 p.rows

noncomputable def gate (p : Packet) (s : Sheet) (bits k : Nat) :=
  inspect s.g s.reg (mark (current p k) bits) s.page.D.toNat k

noncomputable def trial (p : Packet) (s : Sheet) (bits k m n : Nat) :=
  (((current p k).slots.drop m).take n).all (good s (mark (current p k) bits) bits k)

noncomputable def rest (p : Packet) (s : Sheet) (bits k m : Nat) :=
  ((current p k).slots.drop m).all (good s (mark (current p k) bits) bits k)

end Upper29.Cover.Ends.Fast.Cruise
