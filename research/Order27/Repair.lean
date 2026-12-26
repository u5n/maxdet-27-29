import Order27.Clone

/-! # Quantitative descent to the clustered locus

Every nonclustered matrix of high determinant admits a strictly better
one with exactly the same principal deletion. The improvement is uniform
on the whole interval from the Tamura value to the relaxed maximum.
-/
namespace Order27.Extensions
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Mat ι}

def OrdinaryMatrix (G : Mat ι) := ∀ i j, i ≠ j → G i j = -1 ∨ G i j = 3

omit [Fintype ι] in
theorem edit_front (G : Mat ι) (i j : ι) (w : ℚ) :
    front G i = front (edit G i j w) i := by
  ext k l
  exact (edit_other _ _ (fun e => k.property e.1) (fun e => l.property e.2)).symm

theorem exceptional_move (p : High G) (bad : ¬ OrdinaryMatrix G) :
    ∃ H, High H ∧ step5 (level G) ≤ level H ∧ ∃ i, front G i = front H i := by
  unfold OrdinaryMatrix at bad
  push Not at bad
  obtain ⟨i,j,ne,n1,n3⟩ := bad
  rcases p.entries ne with a|b|c|d
  · obtain ⟨h,l⟩ := p.fix5 ne a
    exact ⟨_,h,l,i,edit_front _ _ _ _⟩
  · exact (n1 b).elim
  · exact (n3 c).elim
  · obtain ⟨h,l⟩ := p.fix7 ne d
    exact ⟨_,h,(step5_le_step7 p.large).trans l,i,edit_front _ _ _ _⟩

theorem ordinary_of_level (p : High G) (l : top < step5 (level G)) : OrdinaryMatrix G := by
  by_contra bad
  obtain ⟨_,h,inc,_⟩ := exceptional_move p bad
  exact l.not_ge (inc.trans h.upper)

theorem jump_le_step5 {t : ℚ} (l : low ≤ t) : jump t ≤ step5 t := by
  unfold low at l
  unfold jump step5 advance
  linarith only [l]

theorem one_step (p : High G) (nc : ¬ Clustered G) :
    ∃ H, High H ∧ jump (level G) ≤ level H ∧ ∃ i, front G i = front H i := by
  by_cases letters : OrdinaryMatrix G
  · by_contra fail
    apply nc
    refine ⟨letters,?_⟩
    intro i j ij edge k ki kj
    by_contra bad
    have ne : profile G i j i ≠ profile G i j j :=
      fun eq => bad (congrFun eq ⟨k,ki,kj⟩)
    obtain ⟨a,b,_,h,inc⟩ := better_clone p ij edge ne
    exact fail ⟨_,⟨h,p.size,p.large.trans ((jump_improves p.large).le.trans inc)⟩,
      inc,b,(front_clone G a b).symm⟩
  · obtain ⟨H,h,inc,rest⟩ := exceptional_move p letters
    exact ⟨H,h,(jump_le_step5 p.large).trans inc,rest⟩

theorem det_increases (p : High G) (inc : jump (level G) ≤ level H) : G.det < H.det :=
  (div_lt_div_iff_of_pos_right scale_pos).mp ((jump_improves p.large).trans_le inc)

/-- A nonclustered relaxation maximizer exists above every nonclustered input. -/
theorem best_outside (r : Relax 27 G) (nc : ¬ Clustered G) :
    ∃ H : Mat ι, Relax 27 H ∧ ¬ Clustered H ∧ G.det ≤ H.det ∧
      ∀ A : Mat ι, Relax 27 A → H.det < A.det → Clustered A := by
  let S := {A : Mat ι | Relax 27 A ∧ ¬ Clustered A}
  have f : S.Finite := (relax_finite 27 ι).subset (fun _ h => h.1)
  obtain ⟨H,hH,best⟩ := f.toFinset.exists_max_image Matrix.det
    ⟨G,f.mem_toFinset.mpr ⟨r,nc⟩⟩
  have h := f.mem_toFinset.mp hH
  refine ⟨H,h.1,h.2,best G (f.mem_toFinset.mpr ⟨r,nc⟩),?_⟩
  intro A hA le
  by_contra c
  exact le.not_ge (best A (f.mem_toFinset.mpr ⟨hA,c⟩))

end Order27.Extensions
