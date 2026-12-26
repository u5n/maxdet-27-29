import Cover.RapidCorrect

/-! The same natural arithmetic for the preceding extension stage. -/
namespace Upper29.Cover.Sprint.Rush
open Ends.Rapid

def walk (halt : Nat → Nat → Nat → Nat → Bool)
    (i d q z R prev : Nat) : List Line → Bool
  | [] => halt d q z R
  | b::rest =>
    let x := Nat.shiftLeft d 80
    let l := costL (expand b.bits i) x i b.sum
    let h := costR q b.sum
    let m := Nat.mul 4 (unpack b.bits i).toNat
    let c := b.cost.toNat
    let step := fun t rem => walk halt (Nat.add i 1) (Nat.add x t) (Nat.add q t)
      (Nat.add (Nat.shiftLeft z 4) t) rem t rest
    both step c R m (if b.twin then prev else 13) l h

def valid (a : Book) (src : Layer) (i : Nat) (g : Raw) (p : Page) : Bool :=
  suitable g 26 && (key 26 g == src.get i) &&
    p.algebra g 26 goal && (decide (0 ≤ p.floor) &&
    walk (finish a p) 0 0 0 0 (29*p.W-p.floor).toNat 13 p.lines)

theorem walk_eq (halt : Nat → Nat → Nat → Nat → Bool)
    (i d q z R prev : Nat) (lines : List Line) :
    walk halt i d q z R prev lines = Sprint.walk halt i d q z R prev lines := by
  induction lines generalizing i d q z R prev with
  | nil => rfl
  | cons b rest ih =>
    rw [walk,Sprint.walk]
    simp only [ih,both_eq]
    rfl

theorem ready {a : Book} {src : Layer} {i : Nat} {g : Raw} {p : Page}
    (ok : valid a src i g p = true) : Sprint.valid a src i g p = true := by
  rw [valid,walk_eq] at ok
  exact ok

end Upper29.Cover.Sprint.Rush
