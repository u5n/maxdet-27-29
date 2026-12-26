import Global27.Certificate
import Global27.Steps
import Order27.Integral

/-! # Evaluation on the same minors used by the branch-and-bound search

No rational computation is required by the search. The i-th pivot
contributes the mark of D_i D_(i+1), where D_i is the unscaled determinant
of the initial i by i principal submatrix.
-/
namespace Global27
open Matrix
open Order27 (Mat liftQ liftQ_apply liftQ_pd liftQ_det face face_pd face_det q RationalGram)

variable {r i : ℕ} {g : Block}

def Witt.charge (C : Witt) (w : Line) := C.eval (w.num.natAbs*w.den.natAbs)

def Witt.total (C : Witt) (f : Frame) : ℕ → Fin 4
  | 0 => 0
  | n+1 => C.total f n + C.charge (f.row n)

def screen (tests : List Witt) (g : Block) (r : ℕ) :=
  let f := setup g r
  tests.all (fun C => C.total f r == 0)

def slope (g : Block) (i : ℕ) : Fin i → ℚ := fun j => (cell g j i : ℚ)

theorem Good.face (h : Good g (i+1)) :
    (liftQ (mat g (i+1))).submatrix (slot i) (slot i) =
      Order27.face (liftQ (mat g i)) (slope g i) 27 := by
  change liftQ ((mat g (i+1)).submatrix (slot i) (slot i)) = _
  rw [h.step]
  ext (j|⟨⟩) (k|⟨⟩)
  · rfl
  · rfl
  · rfl
  · change ((27 : ℤ) : ℚ) = 27
    norm_num

theorem Good.pivot (h : Good g (i+1)) :
    let p := 27 - q (liftQ (mat g i)) (slope g i) (slope g i)
    0 < p ∧ p * ((mat g i).det.natAbs:ℚ) = (mat g (i+1)).det.natAbs := by
  dsimp only
  have h0 := h.down (Nat.le_succ i)
  have pd := liftQ_pd h0.pd
  have pos := (liftQ_pd h.pd).submatrix (slot i).injective
  have eq := Matrix.det_submatrix_equiv_self (slot i) (liftQ (mat g (i+1)))
  rw [h.face,face_pd pd] at pos
  rw [h.face,face_det pd,liftQ_det,liftQ_det] at eq
  refine ⟨pos,?_⟩
  rw [←Int.cast_natCast (mat g i).det.natAbs,←Int.cast_natCast (mat g (i+1)).det.natAbs,Int.natCast_natAbs,Int.natCast_natAbs,
    abs_of_pos h0.pos,abs_of_pos h.pos,mul_comm]
  exact eq

theorem marks (C : Witt) (h : Good g r) (hi : i ≤ r) :
    C.Certificate (liftQ (mat g i)) (C.total (setup g r) i) := by
  induction i with
  | zero => exact Witt.Certificate.empty C _
  | succ i ih =>
    have old := h.down (show i ≤ r by omega)
    have next := h.down hi
    have add := (ih (by omega)).bordered (liftQ_pd old.pd) (slope g i) next.pivot.1
    have after := add.reindex (slot i).symm
    rw [←next.face,submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at after
    have hn := Int.natAbs_pos.mpr next.pos.ne'
    have hd := Int.natAbs_pos.mpr old.pos.ne'
    rw [C.mark_repr hn hd next.pivot.2] at after
    rw [Witt.total,Witt.charge,setup_row hi]
    dsimp only
    rw [(setup_valid next).det,(setup_valid old).det]
    exact after

theorem pass (tests : List Witt) (h : Good g r)
    (ok : RationalGram (liftQ (mat g r))) : screen tests g r = true := by
  rw [screen]
  rw [List.all_eq_true]
  intro C _
  exact beq_iff_eq.mpr ((marks C h le_rfl).zero ok)

end Global27
