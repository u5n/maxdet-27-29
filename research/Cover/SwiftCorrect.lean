import Cover.Swift

namespace Upper29.Cover.Ends.Swift
open Sprint Global29

theorem ite_bool {α : Type} (c : Bool) (x y : α) :
    cond c x y = if c then x else y := by cases c <;> rfl

theorem eqb (a b : Nat) : Nat.beq a b = true ↔ a = b := by
  change (a == b) = true ↔ a = b
  simp

theorem beam_eq (f : Hit) (up : Bool) (c R m d y n : Nat) :
    beam f up c R m d y n = Rapid.next f up c R m d y n := by
  induction n generalizing d y with
  | zero => rfl
  | succ n ih =>
    rw [Rapid.next,← ih]
    cases up <;> rfl

theorem branches_eq (f : Hit) (c R m hi L H : Nat) :
    branches f c R m hi L H = Rapid.both f c R m hi L H := by
  unfold branches Rapid.both
  dsimp only
  simp only [beam_eq,ite_bool]

theorem crawl_eq (a : Gate) (halt : End) (i d q z R prev : Nat)
    (hold : Bool) (lines : List Line) :
    crawl a halt i d q z R prev hold lines = Rapid.walk a halt i d q z R prev hold lines := by
  induction lines generalizing i d q z R prev hold with
  | nil => rfl
  | cons b rest ih =>
    rw [Rapid.walk]
    dsimp only
    simp only [← ih,← branches_eq,← ite_bool]
    rfl

theorem scan_eq (p e a b n : Nat) : scan p e a b n = Valve.scan p e a b n := by
  induction n generalizing e a b with
  | zero => rfl
  | succ n ih =>
    rw [Valve.scan,← ih]
    have aux (x y : Bool) : cond (Nat.beq (Nat.mod e p) 0) x y = if e%p=0 then x else y := by
      simp only [ite_bool,eqb];rfl
    rw [← aux]
    rfl

theorem gate (n p : Nat) (y : Bool) :
    (!(Nat.beq (Nat.mod n p) 0) || y) = if n%p=0 then y else true := by
  cases h : Nat.beq (Nat.mod n p) 0
  · rw [ite_eq_right (by intro t;have h' := (eqb (Nat.mod n p) 0).mpr t;rw [h] at h';contradiction)]
    rfl
  rw [ite_eq_left (show n % p = 0 from (eqb _ _).mp h)]
  rfl

theorem check_eq (v : Valve) (e : Nat) : check v e = v.allow e := by
  unfold check Valve.allow
  dsimp only
  simp only [ite_bool,eqb,gate,scan_eq]
  rfl

theorem tests_eq (xs : List Valve) (e : Nat) :
    tests xs e = xs.all (fun v => v.allow e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.all_cons,← ih,← check_eq];rfl

theorem allow_eq (s : Screen) (e : Nat) : allow s e = s.allow e := by
  unfold allow Screen.allow
  dsimp only
  rw [tests_eq,gate]
  rfl

theorem pro_eq (p : Probe) (W E d q : Nat) : pro p W E d q = probe p W E d q := by
  unfold pro
  dsimp only
  rw [Rapid.lower]
  rfl

theorem probes_eq (xs : List Probe) (W E d q : Nat) :
    probes xs W E d q = xs.all (fun p => probe p W E d q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.all_cons,← ih,← pro_eq];rfl

theorem finish_eq (a : Register) (p : Page) (s : Screen) (peak : Nat) :
    finish a p s peak = Rapid.finish a p s.allow peak := by
  funext d q tag R
  unfold finish
  dsimp only
  rw [allow_eq,probes_eq]
  rfl

theorem ok_eq (s : Sheet) (layer : Layer) (i : Nat) :
    ok s layer i = s.ok layer i := by
  rw [← Rapid.ok_eq,ok,crawl_eq,finish_eq]
  rfl

theorem ready {s : Sheet} {layer : Layer} {i : Nat} (h : ok s layer i = true) :
    s.ok layer i = true := (ok_eq s layer i).symm.trans h

end Upper29.Cover.Ends.Swift
