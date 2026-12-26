import Cover.Rapid

namespace Upper29.Cover.Ends.Rapid
open Sprint

theorem lower (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  exact Bool.eq_iff_iff.mpr (by simp)

theorem next_eq (f : Nat → Nat → Bool) (up : Bool) (c R m d y n : Nat) :
    next f up c R m d y n = Sprint.ray f up c R m d y n := by
  induction n generalizing d y with
  | zero => rfl
  | succ n ih =>
    rw [next,Sprint.ray]
    rw [ih]
    rfl

theorem both_eq (f : Nat → Nat → Bool) (c R m hi L H : Nat) :
    both f c R m hi L H = Sprint.choose f c R m hi L H := by
  have low (v : Nat) : (if Nat.ble hi v then hi else v) = min hi v := by
    rw [lower,Nat.min_def];simp
  unfold both
  dsimp only
  rw [low,next_eq,next_eq]
  rfl

theorem walk_eq (a : Gate) (halt : Nat → Nat → Nat → Nat → Bool)
    (i d q z R prev : Nat) (hold : Bool) (lines : List Line) :
    walk a halt i d q z R prev hold lines = Ends.walk a halt i d q z R prev hold lines := by
  induction lines generalizing i d q z R prev hold with
  | nil => rfl
  | cons b rest ih =>
    rw [walk,Ends.walk]
    dsimp only
    simp only [ih,both_eq]
    rfl

theorem hit_eq (a : Register) (z e : Nat) : hit a z e = a.hit z e := by
  unfold hit
  dsimp only
  rw [lower]
  rfl

theorem finish_eq (a : Register) (p : Page) (accept : Nat → Bool) (peak : Nat) :
    finish a p accept peak = checkEnd a p accept peak := by
  funext d q tag R
  unfold finish
  dsimp only
  rw [lower,hit_eq]
  rfl

theorem ok_eq (s : Sheet) (layer : Layer) (i : Nat) :
    ok s layer i = s.ok layer i := by
  rw [ok,walk_eq,finish_eq]
  rfl

theorem ready {s : Sheet} {layer : Layer} {i : Nat} (h : ok s layer i = true) :
    s.ok layer i = true := (ok_eq s layer i).symm.trans h

end Upper29.Cover.Ends.Rapid
