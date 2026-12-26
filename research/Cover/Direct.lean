import Cover.CruiseCorrect

/-! Direct recursors for the 28-point address checks. -/
namespace Upper29.Cover.Ends.Fast.Direct
open Global29

noncomputable def all (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i later => p i && later) n

noncomputable def scan (a b n : Nat) : Int :=
  Nat.rec (motive:=fun _ => Nat → Nat → Int) (fun _ _ => 0)
    (fun _ later a b =>
      if b=1 then 1 else if a=0 then 0 else
      let c := if a%2=1 then a else b-a
      let v := later (b%c) c
      if Jacobi.flip c b != (a%2 == 0 && b%4 == 3) then -v else v) n a b

noncomputable def drop (D e m : Nat) : Bool :=
  (m%2 == 1) && (e%m == 0) && (Nat.gcd m (e/m) == 1) &&
  (Nat.gcd m D == 1) && (scan ((m-D%m)%m) m 128 == -1)

def val (r : Register) (k : Nat) :=
  Nat.land (Nat.shiftRight r.dets (Nat.mul 144 k)) 22300745198530623141535718272648361505980415

def word (r : Register) (k : Nat) :=
  Nat.land (Nat.shiftRight r.tags (Nat.mul 108 k)) 324518553658426726783156020576255

noncomputable def point (a : Trim) (r : Register) (D k : Nat) : Bool :=
  let j := Nat.land (Nat.shiftRight a.remap (Nat.mul 16 k)) 65535
  let e := val r k
  if j<a.size then
    Nat.beq (val a.reg j) e && Nat.beq (word a.reg j) (word r k) && Nat.ble e a.ceiling
  else if j = 65535 then
    Nat.ble e a.ceiling && Nat.ble (Nat.mul e a.ceiling) (Nat.mul goal.toNat D)
  else if j = 65534 then !(a.branch.allow (word r k))
  else drop D e (a.factor j)

noncomputable def head (p : Packet) (s : Sheet) : Bool :=
  let a := p.trim
  let D := s.page.D.toNat
  let r := a.reg
  (a.branch.check s.g && all s.reg.size (point a s.reg D)) &&
  (all (r.size-1) (fun i => Nat.ble (val r (Nat.add i 1)) (val r i)) && enough r D p.blocks.length)

noncomputable def census (p : Packet) (s : Sheet) (n h m : Nat) : Bool :=
  head p s && prepared p.trim.reg s.page.D.toNat 0 p.blocks &&
    (p.trim.size == n) && (p.blocks.length == h) && (area p.blocks == m)

noncomputable def band (s : Sheet) (k : Nat) (z : Band) : Bool :=
  Cruise.inspect s.g s.reg z.bar s.page.D.toNat k &&
  (z.bar.keep == flags z.slots) &&
  z.slots.all fun t => Cruise.pair s z.bar k t.1 (tickets pool t.2)

noncomputable def bands (s : Sheet) (k : Nat) (zs : List Band) : Bool :=
  List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun z _ later k => band s k z && later (Nat.add k 1)) zs k

noncomputable def tail (p : Packet) (s : Sheet) :=
  bands (p.trim.next s) 0 p.rows

end Upper29.Cover.Ends.Fast.Direct
