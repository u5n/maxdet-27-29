import Cover.PruneKernel
import Cover.Sheets.H0000

/-!
# Checks which can be run independently of the prefix traversal

Only the 27-point matrix and determinant of the original sheet enter
the tail checks. The actual connection is made by definitional equality
of both fields, independently at every task. One expensive reduction
can be split into a sequence of checked intervals.
-/
namespace Upper29.Cover.Ends.Fast

noncomputable def sample (g : Raw) (D : Nat) : Sheet :=
  {s0000 with g:=g, page:={s0000.page with D:=D}}

noncomputable def atSample (p : Packet) (g : Raw) (D : Nat) :=
  p.trim.next (sample g D)

noncomputable def segment (p : Packet) (s : Sheet) (bits k n : Nat) :=
  ticks bits pool s k ((p.rows.drop k).take n)

noncomputable def suffix (p : Packet) (s : Sheet) (bits k : Nat) :=
  ticks bits pool s k (p.rows.drop k)

variable {p : Packet} {g : Raw} {D k n bits : Nat} {s : Sheet}

theorem segments (checked : segment p s bits k n = true)
    (more : suffix p s bits (k+n) = true) : suffix p s bits k = true := by
  unfold suffix at *
  unfold segment at checked
  rw [← List.drop_drop] at more
  generalize p.rows.drop k = z at *
  induction n generalizing k z with
  | zero => exact more
  | succ n ih =>
    cases z with
    | nil => rfl
    | cons x xs =>
      simp only [List.take_succ_cons,ticks,Bool.and_eq_true] at checked ⊢
      rw [List.drop_succ_cons,show k+(n+1)=k+1+n by omega] at more
      exact ⟨checked.1,ih xs checked.2 more⟩

theorem assembled (ok : suffix p (atSample p g D) bits 0 = true) :
    p.ticks (sample g D) bits = true := ok

end Upper29.Cover.Ends.Fast
