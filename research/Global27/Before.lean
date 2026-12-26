import Global27.Reduced

/-! # Local obstruction before pairing

If one more border can yield an integral square Gram, its last pivot
has the square class of the current determinant. Thus the fifteen
local tests may run separately on the two order-26 faces. No
assumption about the other face is needed to perform this filter.
-/
namespace Global27
open Matrix Exact
open Order27 (liftQ liftQ_pd candidate_factor)

def front (tests : List Witt) (f : Frame) (r : ℕ) (e : ℤ) :=
  tests.all fun C =>
    C.total f r + C.eval (e.natAbs*f.det.natAbs) + C.eval e.natAbs == 0

variable {g : Block} {r d : ℕ} {x : Vec} {C : Witt} {t : Fin 4}

theorem old_mat (g : Block) (r : ℕ) (x : Vec) : mat (new g r x) r = mat g r := by
  ext i j
  exact congrArg (fun A : Large r => A (.inl i) (.inl j)) (mat_new g r x)

theorem Witt.Certificate.push
    (ok : C.Certificate (liftQ (mat g r)) t) (_good : Good g r)
    (next : Good (new g r x) (r+1)) :
    C.Certificate (liftQ (mat (new g r x) (r+1)))
      (t+C.eval ((mat (new g r x) (r+1)).det.natAbs * (mat g r).det.natAbs)) := by
  let g' := new g r x
  have add := ok
  rw [← old_mat g r x] at add
  have a := add.bordered (liftQ_pd (next.down (Nat.le_succ r)).pd)
    (slope g' r) next.pivot.1
  have h := a.reindex (slot r).symm
  rw [←next.face,submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at h
  rw [C.mark_repr (Int.natAbs_pos.mpr next.pos.ne')
    (Int.natAbs_pos.mpr (next.down (Nat.le_succ r)).pos.ne') next.pivot.2,
    old_mat] at h
  exact h

variable {G : Sq 27} {s : Set27} {f : Fin 25 → I} {i j : I}

theorem Place.precheck (h : Place G s (mat g 25) f) (c : Candidate G d)
    (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j)
    (full : insert j (insert i s) = Finset.univ) (tests : List Witt) :
    front tests (setup g 25) 25 (vol G (insert i s)) = true := by
  have one := h.extend c hi (proj_col G f i)
  have both := one.extend c (show j ∉ insert i s by simp [hj,ne.symm])
    (proj_col G (add f i) j)
  rw [full] at both
  obtain ⟨e,eq⟩ := both.full
  have pd := both.good c
  have gram := (candidate_factor c).reindex e
  change Order27.RationalGram (liftQ (G.submatrix e e)) at gram
  rw [eq] at gram
  have det := both.det
  rw [vol_all] at det
  rw [front,List.all_eq_true]
  intro C _
  have a := (marks C (h.good c) le_rfl).push (h.good c) (one.good c)
  have b := a.push (one.good c) pd
  have hit := b.zero gram
  have abs : G.det.natAbs = d^2 := by rw [c.square,Int.natAbs_pow,Int.natAbs_natCast]
  have dp : d ≠ 0 := by
    intro z
    have q := c.pd.det_pos
    rw [c.square,z] at q
    simp at q
  rw [←det,abs,mul_comm (d^2),C.scale (Int.natAbs_pos.mpr (one.good c).pos.ne')
    (Nat.pos_of_ne_zero dp)] at hit
  rw [beq_iff_eq,one.det,(setup_valid (h.good c)).det]
  exact hit

end Global27
