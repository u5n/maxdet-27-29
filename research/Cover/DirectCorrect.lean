import Cover.Direct

namespace Upper29.Cover.Ends.Fast.Direct
open Global29

theorem lower (x y : Nat) : Nat.ble x y = decide (x ≤ y) := by
  exact Bool.eq_iff_iff.mpr (by simp)

theorem all_eq (n : Nat) (p : Nat → Bool) : all n p = every n p := by
  unfold every
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.all_append,← ih]
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    rw [Bool.and_comm]
    rfl

theorem scan_eq (a b n : Nat) : scan a b n = Jacobi.scan a b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Jacobi.scan];simp only [← ih];rfl

theorem drop_eq (D e m : Nat) : drop D e m = Jacobi.drop D e m := by
  rw [drop,scan_eq]
  rfl

theorem point_eq (a : Trim) (r : Register) (D : Nat) : point a r D = a.check r D := by
  funext k
  unfold point
  dsimp only
  simp only [lower,drop_eq]
  rfl

theorem head_eq (p : Packet) (s : Sheet) : head p s = p.head s := by
  unfold head
  dsimp only
  simp only [all_eq,point_eq,lower]
  rfl

theorem band_eq (s : Sheet) (k : Nat) (z : Band) :
    band s k z = z.check pool s k := by
  simp only [band,Cruise.inspect_eq,Cruise.pair_eq]
  rfl

theorem bands_eq (s : Sheet) (k : Nat) (zs : List Band) :
    bands s k zs = Fast.bands pool s k zs := by
  induction zs generalizing k with
  | nil => rfl
  | cons z zs ih => rw [Fast.bands,← band_eq,← ih];rfl

variable {p : Packet} {s : Sheet} {n h m : Nat}

theorem header (yes : census p s n h m = true) : p.census s n h m = true := by
  rw [census,head_eq] at yes
  exact yes

theorem footer (yes : tail p s = true) : p.tail s = true := by
  rw [tail,bands_eq] at yes
  exact yes

end Upper29.Cover.Ends.Fast.Direct
