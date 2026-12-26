import Types29.Formulas
import Types29.Fischer

namespace Types29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 5}
variable (t : Frame X f C)
include t

theorem other (i j : J) (ne : i ≠ j) :
    moment (sizes f) C j i = sizes f i * sizes f j * C i j :=
  (congrArg (fun A : Sq 5 => A i j) t.mirror).trans (moment_off _ _ ne)

set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem formula3 : vol (moment (sizes f) C) {0,1,2} =
    D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) := by
  let u : Fin 3 → J := ![0,1,2]
  have fr := fringe_eq (moment (sizes f) C) ∅ {0,1,2} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 5)) (Fin 3)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D3,← det3]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)

theorem formula4 : vol (moment (sizes f) C) {0,1,2,3} =
    D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) := by
  let u : Fin 4 → J := ![0,1,2,3]
  have fr := fringe_eq (moment (sizes f) C) ∅ {0,1,2,3} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 5)) (Fin 4)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D4,← det4]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 3 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 3 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 3 by decide)
  · exact t.other 0 3 (by decide)
  · exact t.other 1 3 (by decide)
  · exact t.other 2 3 (by decide)
  · exact moment_diag (sizes f) C 3 (t.self 3)

theorem formula5 : (moment (sizes f) C).det =
    D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) := by
  rw [D5,← det5]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 4 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 4 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 4 by decide)
  · exact t.other 0 3 (by decide)
  · exact t.other 1 3 (by decide)
  · exact t.other 2 3 (by decide)
  · exact moment_diag (sizes f) C 3 (t.self 3)
  · exact moment_off (sizes f) C (show (3 : J) ≠ 4 by decide)
  · exact t.other 0 4 (by decide)
  · exact t.other 1 4 (by decide)
  · exact t.other 2 4 (by decide)
  · exact t.other 3 4 (by decide)
  · exact moment_diag (sizes f) C 4 (t.self 4)

theorem prefix3 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) * Scalar.diag (sizes f 3) * Scalar.diag (sizes f 4) := by
  have b := finish_two t.positive t.mirror (S:={0,1,2}) (i:=3) (j:=4)
    (by decide) (by decide) (by decide)
  rw [t.formula3,moment_diag _ _ 3 (t.self 3),moment_diag _ _ 4 (t.self 4)] at b
  exact (t.goal high).trans b

theorem prefix4 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤
      D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) * Scalar.diag (sizes f 4) := by
  have b := finish_one t.positive t.mirror (S:={0,1,2,3}) (i:=4)
    (by decide) (by decide)
  rw [t.formula4,moment_diag _ _ 4 (t.self 4)] at b
  exact (t.goal high).trans b

theorem prefix5 (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Scalar.target (shape (sizes f)) ≤ D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) :=
  (t.goal high).trans_eq t.formula5

theorem quotient :
    D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) /
      weight (shape (sizes f)) = (compressed (sizes f) C).det := by
  have pos := Finset.prod_pos (s:=Finset.univ) (fun i _ => count_positive t.sur i)
  rw [← t.formula5,moment_det]
  have w : weight (shape (sizes f)) = ∏ i, sizes f i := by rw [Fin.prod_univ_five];rfl
  rw [w,Int.mul_ediv_cancel_left _ pos.ne']

end Types29.Frame
