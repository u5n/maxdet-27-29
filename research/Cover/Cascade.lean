import Cover.Forced
import Cover.Rates

/-!
# The safe direction of the constrained scan

The proof carries both the current cursor and the implication needed to
justify the forced-equality mode. No equality proof is read from a hint.
-/
namespace Upper29.Cover.Ends
open Sprint

variable {g : Raw} {b : Input} {p : Page} {a : Gate} {reg : Register}
    {peak : ℕ} {accept : ℕ → Bool}

theorem walk_safe (v : p.Valid g 27 goal) (cap : Page.Cap g b 27)
    (ok : a.check g = true) (guard : Bound a g b)
    (seen : span a reg accept p peak = true) (room : total (p.price b) 27 < 29*p.W-p.floor) :
    checkEnd reg p accept peak (wide b 27) (sumD b 27) (tag b 27)
      (29*p.W-p.floor-total (p.price b) 27).toNat = true := by
  let budget := 29*p.W-p.floor
  let must := a.force (tag b a.f)
  have go (i : ℕ) (hi : i ≤ 27) :
      ∃ hold : Bool, (hold = true → must = true) ∧
      walk a (checkEnd reg p accept peak) i (wide b i) (sumD b i) (tag b i)
        (budget-total (p.price b) i).toNat (prev b i) hold (p.lines.drop i) = true := by
    induction i with
    | zero =>
      rw [span,Bool.and_eq_true] at seen
      refine ⟨false,by simp,?_⟩
      simpa only [wide,sumD,tag,total,sub_zero,prev,List.drop_zero] using seen.2
    | succ i ih =>
      obtain ⟨hold,mode,old⟩ := ih (by omega)
      let lock := (i == a.f) && a.force (tag b i)
      let freeze := hold || lock
      have locked (h : lock = true) : must = true := by
        obtain ⟨e,x⟩ := Bool.and_eq_true_iff.mp h
        rw [beq_iff_eq] at e
        rwa [e] at x
      have level (h : freeze = true) : must = true :=
        (Bool.or_eq_true_iff.mp h).elim mode locked
      refine ⟨freeze,level,?_⟩
      have lt : i < p.lines.length := by rw [v.rows];omega
      have row : p.row i = p.lines[i] := by rw [Page.row,List.getElem?_eq_getElem lt];rfl
      rw [List.drop_eq_getElem_cons lt,← row,walk,Bool.or_eq_true] at old
      have main := old.resolve_left (by
        rintro no
        obtain ⟨on,same⟩ := Bool.and_eq_true_iff.mp no
        have hp := guard.same ok cap (locked on)
        have eq : i=a.f := beq_iff_eq.mp (Bool.and_eq_true_iff.mp on).1
        rw [eq,hp] at same
        contradiction)
      have eqPrev (pos : 0 < i) : prev b i = Sprint.digit b (i-1) := by
        cases i with
        | zero => omega
        | succ j => rfl
      have bound : Sprint.digit b i ≤ (if (p.row i).twin then prev b i else 13) := by
        split
        next t =>
          obtain ⟨pos,same⟩ := v.twins ⟨i,hi⟩ t
          change 0 < i at pos
          have step := (cap i hi).2.2 pos same
          rw [eqPrev pos];unfold Sprint.digit;omega
        exact (digit_spec cap hi).2
      have positive : 0 < unpack (p.row i).bits i := v.main ⟨i,hi⟩
      have pay := cost_eq v cap hi
      have space : total (p.price b) (i+1) < budget := (v.price_le b hi).trans_lt room
      rw [total] at space
      have small : cost (p.row i) b i < (budget-total (p.price b) i).toNat := by omega
      have change : (budget-total (p.price b) (i+1)).toNat =
          (budget-total (p.price b) i).toNat - cost (p.row i) b i := by rw [total];omega
      rw [change]
      split at main
      next forced =>
        obtain ⟨on,t⟩ := Bool.and_eq_true_iff.mp forced
        obtain ⟨pos,same⟩ := v.twins ⟨i,hi⟩ t
        change 0 < i at pos
        have eq : prev b i = Sprint.digit b i := by
          rw [eqPrev pos, Sprint.digit, Sprint.digit,guard (level on) (i-1) (by omega) i hi same]
        dsimp only at main
        rw [eq,← sq,Bool.or_eq_true,beq_iff_eq] at main
        exact main.resolve_left (Nat.sub_pos_of_lt small).ne'
      next =>
        exact Sprint.choose_safe main (by omega) bound small
  obtain ⟨hold,_,e⟩ := go 27 le_rfl
  rw [show p.lines.drop 27 = [] by rw [← v.rows,List.drop_length],walk] at e
  exact e

end Upper29.Cover.Ends
