import Cover.Cruise

namespace Upper29.Cover.Ends.Fast.Cruise

theorem climb_eq (D N T z n : Nat) : climb D N T z n = run D N T z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [run,← ih];rfl

theorem scan_eq (D N T r : Nat) : scan D N T r = chase D N T r := by
  rw [scan,climb_eq,climb_eq]
  rfl

theorem single_eq (u Q q H L D e tags dets keep start n : Nat) :
    single u Q q H L D e tags dets keep start n =
      Fast.single u Q q H L D e tags dets keep start n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fast.single,plain,← ih,← scan_eq];rfl

theorem cycle_eq (r : Register) (a : Bar) (D e : Nat) :
    cycle r a D e = Fast.cycle r a D e := by rw [cycle,single_eq];rfl

theorem inspect_eq (g : Raw) (r : Register) (a : Bar) (D k : Nat) :
    inspect g r a D k = Fast.inspect g r a D k := by
  unfold inspect
  dsimp only
  rw [cycle_eq]
  rfl

theorem restore_eq (g : Raw) (x : Nat) (halt : Nat → Bool)
    (v : List Tile) (i z n : Nat) :
    restore g x halt v i z n = Ends.restore g x halt v i z n := by
  induction n generalizing v i z with
  | zero => rfl
  | succ n ih =>
    rw [Ends.restore]
    simp only [← ih]
    rfl

theorem pair_eq (s : Sheet) (a : Bar) (k l : Nat) (visit : Callback) :
    pair s a k l visit = Ends.pair s a k l visit := by rw [pair,restore_eq];rfl

theorem good_eq (s : Sheet) (a : Bar) (bits k : Nat) :
    good s a bits k = (fun t => evenFlag bits t.1 || Ends.pair s a k t.1 (tickets pool t.2)) := by
  funext t
  rw [good,pair_eq]

theorem tick_eq (s : Sheet) (bits k : Nat) (z : Band) :
    tick s bits k z = Fast.tick bits pool s k z := by
  simp only [tick,Fast.tick,inspect_eq,good_eq]

theorem ticks_eq (s : Sheet) (bits k : Nat) (zs : List Band) :
    ticks s bits k zs = Fast.ticks bits pool s k zs := by
  induction zs generalizing k with
  | nil => rfl
  | cons z zs ih => rw [Fast.ticks,← tick_eq,← ih];rfl

variable {p : Packet} {s : Sheet} {bits k m n : Nat}

theorem checkedSegment (yes : segment p s bits k n = true) :
    Fast.segment p s bits k n = true := by rw [segment,ticks_eq] at yes;exact yes

theorem checkedSuffix (yes : suffix p s bits k = true) :
    Fast.suffix p s bits k = true := by rw [suffix,ticks_eq] at yes;exact yes

theorem checkedWhole (yes : whole p s bits = true) :
    p.ticks s bits = true := by rw [whole,ticks_eq] at yes;exact yes

theorem checkedGate (yes : gate p s bits k = true) :
    Fast.gate p s bits k = true := by rw [gate,inspect_eq] at yes;exact yes

theorem checkedTrial (yes : trial p s bits k m n = true) :
    Fast.trial p s bits k m n = true := by
  simp only [trial,good_eq] at yes
  exact yes

theorem checkedRest (yes : rest p s bits k m = true) :
    Fast.rest p s bits k m = true := by
  simp only [rest,good_eq] at yes
  exact yes

end Upper29.Cover.Ends.Fast.Cruise
