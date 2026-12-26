import Cover.Subtask
import Cover.Prune

/-!
# Transfer independent tail checks to the actual sheet

Equality of the sparse matrix and original integer determinant is
mandatory. Both copied values are bound to the proved prefix record.
-/
namespace Upper29.Cover.Ends.Fast

variable {s u : Sheet} {p : Packet} {bits m n k h D : ℕ}
    {ts : List Hint} {g : Raw}

theorem ticks_congr (eg : s.g=u.g) (ed : s.page.D.toNat=u.page.D.toNat)
    (er : s.reg=u.reg) (k : ℕ) (list : List Band) :
    ticks bits pool s k list = ticks bits pool u k list := by
  induction list generalizing k with
  | nil => rfl
  | cons a xs ih =>
    rw [ticks,ticks,ih]
    simp only [tick,pair,eg,ed,er]

theorem Packet.bind (rule : ShortRule) (auth : Cleared pool)
    (pre : p.census s n h m = true) (eq : s.g=g) (vol : s.page.D.toNat=D)
    (hs : p.checkHints (sample g D) bits ts = true)
    (ok : p.ticks (sample g D) bits = true) : Closed (k,s) := by
  have eg : (p.trim.next s).g = (p.trim.next (sample g D)).g := eq
  have ed : (p.trim.next s).page.D.toNat = (p.trim.next (sample g D)).page.D.toNat := by
    change s.page.D.toNat = (D:ℤ).toNat
    rw [Int.toNat_natCast,vol]
  have er : (p.trim.next s).reg = (p.trim.next (sample g D)).reg := rfl
  apply Packet.pruned (ts:=ts) (bits:=bits) rule auth pre
  · have eqfits : fits (p.trim.next s) = fits (p.trim.next (sample g D)) := by
      funext t
      simp only [fits,eg,ed,er]
    unfold Packet.checkHints inspectHints
    rw [eqfits]
    exact hs
  unfold Packet.ticks
  exact (ticks_congr eg ed er _ _).trans ok

end Upper29.Cover.Ends.Fast
