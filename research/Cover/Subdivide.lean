import Cover.Subtask

/-!
A very long list of terminal square tests may occur in one row.
Certify consecutive pieces separately to keep kernel reductions small.
-/
namespace Upper29.Cover.Ends.Fast

noncomputable def current (p : Packet) (k : Nat) :=
  (p.rows.drop k).headD (decodeBand (0,[]))

noncomputable def gate (p : Packet) (s : Sheet) (bits k : Nat) :=
  inspect s.g s.reg (mark (current p k) bits) s.page.D.toNat k

noncomputable def accept (p : Packet) (s : Sheet) (bits k : Nat) (t : Slot) :=
  evenFlag bits t.1 || pair s (mark (current p k) bits) k t.1 (tickets pool t.2)

noncomputable def trial (p : Packet) (s : Sheet) (bits k m n : Nat) :=
  (((current p k).slots.drop m).take n).all (accept p s bits k)

noncomputable def rest (p : Packet) (s : Sheet) (bits k m : Nat) :=
  ((current p k).slots.drop m).all (accept p s bits k)

variable {p : Packet} {s : Sheet} {bits k m n : Nat}

theorem together (left : trial p s bits k m n = true) (right : rest p s bits k (m+n) = true) :
    rest p s bits k m = true := by
  unfold rest at *
  unfold trial at left
  rw [← List.drop_drop] at right
  rw [← List.take_append_drop n ((current p k).slots.drop m),List.all_append,left,right]
  rfl

theorem one_row (first : gate p s bits k = true) (more : rest p s bits k 0 = true) :
    segment p s bits k 1 = true := by
  unfold segment
  unfold gate current at first
  unfold rest accept current at more
  cases hx : p.rows.drop k with
  | nil => rfl
  | cons z xs =>
    rw [hx] at first more
    simp only [List.headD_cons,List.drop_zero] at first more
    simp only [List.take_succ_cons,List.take_zero,ticks,tick,first,more,Bool.true_and,Bool.or_true]

end Upper29.Cover.Ends.Fast
