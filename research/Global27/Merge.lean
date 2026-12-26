import Global27.Fold

/-! # A whole-cell merge by forcing each subsequent clone

Immediately after changing j from b to a, pair j against any remaining
element k carrying b. The clone from k to j would recover the preceding
matrix exactly. Consequently the clone from j to k must increase the
determinant, and the same argument applies until the b-cell is empty.
-/
namespace Global27.Hull
open Order27 Order27.Extensions
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ι → ι} {G : Mat ι} {j a b : ι}

def Ascent (G : Mat ι) (f : ι → ι) (a b : ι) :=
  High (pull G (fuse f a b)) ∧
    (jump^[count f b]) (level (pull G f)) ≤ level (pull G (fuse f a b))

theorem Ascent.lt (p : High (pull G f)) (fj : f j=b) (r : Ascent G f a b) :
    (pull G f).det < (pull G (fuse f a b)).det := by
  have pos : 0 < count f b :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fj⟩⟩
  have rise (k : ℕ) : level (pull G f) < (jump^[k+1]) (level (pull G f)) := by
    induction k with
    | zero => exact jump_improves p.large
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (jump_improves (p.large.trans ih.le))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have le := r.2
  rw [hk] at le
  exact (div_lt_div_iff_of_pos_right scale_pos).mp ((rise k).trans_le le)

theorem force (p : High (pull G f)) (fj : f j=b) (ne : a ≠ b)
    (adj : shade G b a ≠ -1)
    (inc : Rise (pull G f) (pull G (Function.update f j a))) :
    Ascent G f a b := by
  generalize h : count f b = n
  induction n generalizing f j with
  | zero =>
    have q : 0 < count f b :=
      Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fj⟩⟩
    exact (q.ne' h).elim
  | succ n ih =>
    let g := Function.update f j a
    have gj : g j=a := Function.update_self _ _ _
    have size : count g b = n := Nat.succ.inj ((count_update fj ne).trans h)
    have rest : Ascent G g a b := by
      rcases Nat.eq_zero_or_pos n with e|e
      · have q := size.trans e
        rw [Ascent,count_zero q,q]
        exact ⟨inc.1,le_rfl⟩
      obtain ⟨k,hk⟩ := count_pos (size.symm ▸ e)
      have jk : j ≠ k := fun eq => ne (gj.symm.trans ((congrArg g eq).trans hk))
      have fk : f k=b := (Function.update_of_ne jk.symm a f).symm.trans hk
      have edge : pull G g k j ≠ -1 := by rw [off _ _ jk.symm,hk,gj];exact adj
      have back : clone (pull G g) k j = pull G f := revert fj fk jk
      have lt := inc.lt p
      rcases branch inc.1 jk.symm edge with eq|bad|next
      · rw [back] at eq;exact (lt.ne (congrArg Matrix.det eq)).elim
      · rw [back] at bad;exact (lt.asymm (bad.lt inc.1)).elim
      rw [cloned jk,Function.update_self] at next
      exact ih inc.1 hk next size
    have eq : fuse g a b = fuse f a b := fuse_update fj
    rw [Ascent,eq,size] at rest
    rw [Ascent,h,Function.iterate_succ_apply]
    refine ⟨rest.1,le_trans ?_ rest.2⟩
    exact (show Monotone jump from fun _ _ => jump_mono).iterate n inc.2

end Global27.Hull
