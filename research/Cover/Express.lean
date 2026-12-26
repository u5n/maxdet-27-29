import Cover.SwiftCorrect

/-! Direct recursors at the 26-point stage. -/
namespace Upper29.Cover.Sprint.Express
open Ends.Rapid Ends.Swift

def probe (p : Probe) (W E d q : Nat) : Bool :=
  let h := p.scale * p.coeff 26 p.index
  decide (h < 0) ||
    let z := near (costL (expand p.bits 26) d 25 p.sum) (costR q p.sum)
    Nat.ble (Nat.add (Nat.mul h.toNat E) (Nat.mul W (Nat.mul z z))) (Nat.mul W (p.scale^2).toNat)

noncomputable def test (xs : List Probe) (W E d q : Nat) :=
  List.rec (motive:=fun _ => Bool) true (fun v _ later => probe v W E d q && later) xs

noncomputable def accept (a : Book) (p : Page) (d q tag R : Nat) : Bool :=
  !(test p.probes p.W.toNat (Nat.add R p.floor.toNat) d q) || a.hit tag

abbrev State26 := Nat → Nat → Nat → Nat → Nat → Nat → Bool

noncomputable def scan (halt : End) (i d q z R prev : Nat) (lines : List Line) : Bool :=
  List.rec (motive:=fun _ => State26) (fun _ d q z R _ => halt d q z R)
    (fun b _ later i d q z R prev =>
      let x := Nat.shiftLeft d 80
      let l := costL (expand b.bits i) x i b.sum
      let h := costR q b.sum
      let m := Nat.mul 4 (unpack b.bits i).toNat
      let c := b.cost.toNat
      let step := fun t rem => later (Nat.add i 1) (Nat.add x t) (Nat.add q t)
        (Nat.add (Nat.shiftLeft z 4) t) rem t
      branches step c R m (cond b.twin prev 13) l h)
    lines i d q z R prev

noncomputable def valid (a : Book) (src : Layer) (i : Nat) (g : Raw) (p : Page) : Bool :=
  suitable g 26 && (key 26 g == src.get i) &&
    p.algebra g 26 goal && (decide (0 ≤ p.floor) &&
    scan (accept a p) 0 0 0 0 (29*p.W-p.floor).toNat 13 p.lines)

theorem probe_eq (p : Probe) (W E d q : Nat) : probe p W E d q = Sprint.check p W E d q := by
  unfold probe
  dsimp only
  rw [lower]
  rfl

theorem test_eq (xs : List Probe) (W E d q : Nat) :
    test xs W E d q = xs.all (fun p => Sprint.check p W E d q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.all_cons,← ih,← probe_eq];rfl

theorem accept_eq (a : Book) (p : Page) : accept a p = Sprint.finish a p := by
  funext d q tag R
  unfold accept
  rw [test_eq]
  rfl

theorem scan_eq (halt : End) (i d q z R prev : Nat) (lines : List Line) :
    scan halt i d q z R prev lines = Rush.walk halt i d q z R prev lines := by
  induction lines generalizing i d q z R prev with
  | nil => rfl
  | cons b rest ih =>
    rw [Rush.walk]
    simp only [← ih,← branches_eq,← ite_bool]
    rfl

theorem ready {a : Book} {src : Layer} {i : Nat} {g : Raw} {p : Page}
    (ok : valid a src i g p = true) : Sprint.valid a src i g p = true := by
  rw [valid,scan_eq,accept_eq] at ok
  exact Rush.ready ok

end Upper29.Cover.Sprint.Express
