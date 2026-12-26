import Six29.Fischer
import Six29.Formulas

/-!
# Scalar principal minors with one optional gap

For the last two labels we condense the determinant onto a positive
four-by-four minor. The mixed border is expanded once, and the exact
identity in Exact.jacobi justifies integer division.
-/
namespace Six29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 6}
variable (t : Frame X f C)
include t

theorem other (i j : J) (ne : i ≠ j) :
    moment (sizes f) C j i = sizes f i * sizes f j * C i j :=
  (congrArg (fun A : Sq 6 => A i j) t.mirror).trans (moment_off _ _ ne)

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem formula1 : vol (moment (sizes f) C) {0} = Scalar.diag (sizes f 0) := by
  rw [vol_one]
  exact moment_diag _ _ _ (t.self 0)

theorem formula2 : vol (moment (sizes f) C) {1,0} =
    D2 (shape (sizes f)) (C 0 1) := by
  let u : Fin 2 → J := ![0,1]
  have fr := fringe_eq (moment (sizes f) C) ∅ {1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 2)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D2,← det2]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)

theorem formula2_2 : vol (moment (sizes f) C) {2,0} =
    D2_2 (shape (sizes f)) (C 0 2) := by
  let u : Fin 2 → J := ![0,2]
  have fr := fringe_eq (moment (sizes f) C) ∅ {2,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 2)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D2_2,← det2]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact t.other 0 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)

theorem formula2_3 : vol (moment (sizes f) C) {3,0} =
    D2_3 (shape (sizes f)) (C 0 3) := by
  let u : Fin 2 → J := ![0,3]
  have fr := fringe_eq (moment (sizes f) C) ∅ {3,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 2)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D2_3,← det2]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 3 by decide)
  · exact t.other 0 3 (by decide)
  · exact moment_diag (sizes f) C 3 (t.self 3)

theorem formula2_4 : vol (moment (sizes f) C) {4,0} =
    D2_4 (shape (sizes f)) (C 0 4) := by
  let u : Fin 2 → J := ![0,4]
  have fr := fringe_eq (moment (sizes f) C) ∅ {4,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 2)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D2_4,← det2]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 4 by decide)
  · exact t.other 0 4 (by decide)
  · exact moment_diag (sizes f) C 4 (t.self 4)

theorem formula2_5 : vol (moment (sizes f) C) {5,0} =
    D2_5 (shape (sizes f)) (C 0 5) := by
  let u : Fin 2 → J := ![0,5]
  have fr := fringe_eq (moment (sizes f) C) ∅ {5,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 2)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D2_5,← det2]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 5 by decide)
  · exact t.other 0 5 (by decide)
  · exact moment_diag (sizes f) C 5 (t.self 5)

theorem formula3 : vol (moment (sizes f) C) {2,1,0} =
    D3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) := by
  let u : Fin 3 → J := ![0,1,2]
  have fr := fringe_eq (moment (sizes f) C) ∅ {2,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 3)).symm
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

theorem formula3_3 : vol (moment (sizes f) C) {3,1,0} =
    D3_3 (shape (sizes f)) (C 0 1) (C 0 3) (C 1 3) := by
  let u : Fin 3 → J := ![0,1,3]
  have fr := fringe_eq (moment (sizes f) C) ∅ {3,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 3)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D3_3,← det3]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 3 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 3 by decide)
  · exact t.other 0 3 (by decide)
  · exact t.other 1 3 (by decide)
  · exact moment_diag (sizes f) C 3 (t.self 3)

theorem formula3_4 : vol (moment (sizes f) C) {4,1,0} =
    D3_4 (shape (sizes f)) (C 0 1) (C 0 4) (C 1 4) := by
  let u : Fin 3 → J := ![0,1,4]
  have fr := fringe_eq (moment (sizes f) C) ∅ {4,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 3)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D3_4,← det3]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 4 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 4 by decide)
  · exact t.other 0 4 (by decide)
  · exact t.other 1 4 (by decide)
  · exact moment_diag (sizes f) C 4 (t.self 4)

theorem formula3_5 : vol (moment (sizes f) C) {5,1,0} =
    D3_5 (shape (sizes f)) (C 0 1) (C 0 5) (C 1 5) := by
  let u : Fin 3 → J := ![0,1,5]
  have fr := fringe_eq (moment (sizes f) C) ∅ {5,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 3)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D3_5,← det3]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 5 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 5 by decide)
  · exact t.other 0 5 (by decide)
  · exact t.other 1 5 (by decide)
  · exact moment_diag (sizes f) C 5 (t.self 5)

theorem formula4 : vol (moment (sizes f) C) {3,2,1,0} =
    D4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) := by
  let u : Fin 4 → J := ![0,1,2,3]
  have fr := fringe_eq (moment (sizes f) C) ∅ {3,2,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 4)).symm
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

theorem formula4_4 : vol (moment (sizes f) C) {4,2,1,0} =
    D4_4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 4) (C 1 4) (C 2 4) := by
  let u : Fin 4 → J := ![0,1,2,4]
  have fr := fringe_eq (moment (sizes f) C) ∅ {4,2,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 4)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D4_4,← det4]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 4 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 4 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 4 by decide)
  · exact t.other 0 4 (by decide)
  · exact t.other 1 4 (by decide)
  · exact t.other 2 4 (by decide)
  · exact moment_diag (sizes f) C 4 (t.self 4)

theorem formula4_5 : vol (moment (sizes f) C) {5,2,1,0} =
    D4_5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 5) (C 1 5) (C 2 5) := by
  let u : Fin 4 → J := ![0,1,2,5]
  have fr := fringe_eq (moment (sizes f) C) ∅ {5,2,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 4)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D4_5,← det4]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 5 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 5 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 5 by decide)
  · exact t.other 0 5 (by decide)
  · exact t.other 1 5 (by decide)
  · exact t.other 2 5 (by decide)
  · exact moment_diag (sizes f) C 5 (t.self 5)

theorem formula5 : vol (moment (sizes f) C) {4,3,2,1,0} =
    D5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) := by
  let u : Fin 5 → J := ![0,1,2,3,4]
  have fr := fringe_eq (moment (sizes f) C) ∅ {4,3,2,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 5)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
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

theorem formula5_5 : vol (moment (sizes f) C) {5,3,2,1,0} =
    D5_5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 5) (C 1 5) (C 2 5) (C 3 5) := by
  let u : Fin 5 → J := ![0,1,2,3,5]
  have fr := fringe_eq (moment (sizes f) C) ∅ {5,3,2,1,0} u (by simp)
    (by unfold u Function.Injective;decide) (by unfold u;decide)
  let e := (Equiv.emptySum (↥(∅ : SetN 6)) (Fin 5)).symm
  rw [← fr,fringe,← Matrix.det_submatrix_equiv_self e]
  change ((moment (sizes f) C).submatrix u u).det = _
  rw [D5_5,← det5]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 5 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 5 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 5 by decide)
  · exact t.other 0 3 (by decide)
  · exact t.other 1 3 (by decide)
  · exact t.other 2 3 (by decide)
  · exact moment_diag (sizes f) C 3 (t.self 3)
  · exact moment_off (sizes f) C (show (3 : J) ≠ 5 by decide)
  · exact t.other 0 5 (by decide)
  · exact t.other 1 5 (by decide)
  · exact t.other 2 5 (by decide)
  · exact t.other 3 5 (by decide)
  · exact moment_diag (sizes f) C 5 (t.self 5)

private abbrev core : SetN 6 := {3,2,1,0}

private def perm : Fin 5 ≃ core ⊕ Unit where
  toFun := ![.inl ⟨0,by decide⟩,.inl ⟨1,by decide⟩,.inl ⟨2,by decide⟩,
    .inl ⟨3,by decide⟩,.inr ()]
  invFun := Sum.elim (fun i => Fin.ofNat 5 i.val.val) (fun _ => 4)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (⟨i,hi⟩|u)
    · fin_cases i <;> first | rfl | simp [core] at hi
    cases u; rfl

theorem formulaMix : mixed (moment (sizes f) C) core 4 5 =
    mixed5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) (C 0 5) (C 1 5) (C 2 5) (C 3 5) (C 4 5) := by
  rw [mixed,fringe,← Matrix.det_submatrix_equiv_self perm]
  rw [mixed5,← mixed_det]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b
  · exact moment_diag (sizes f) C 0 (t.self 0)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 1 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (0 : J) ≠ 5 by decide)
  · exact t.other 0 1 (by decide)
  · exact moment_diag (sizes f) C 1 (t.self 1)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 2 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (1 : J) ≠ 5 by decide)
  · exact t.other 0 2 (by decide)
  · exact t.other 1 2 (by decide)
  · exact moment_diag (sizes f) C 2 (t.self 2)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 3 by decide)
  · exact moment_off (sizes f) C (show (2 : J) ≠ 5 by decide)
  · exact t.other 0 3 (by decide)
  · exact t.other 1 3 (by decide)
  · exact t.other 2 3 (by decide)
  · exact moment_diag (sizes f) C 3 (t.self 3)
  · exact moment_off (sizes f) C (show (3 : J) ≠ 5 by decide)
  · exact t.other 0 4 (by decide)
  · exact t.other 1 4 (by decide)
  · exact t.other 2 4 (by decide)
  · exact t.other 3 4 (by decide)
  · exact moment_off (sizes f) C (show (4 : J) ≠ 5 by decide)

theorem formula6 : (moment (sizes f) C).det =
    D6 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) (C 0 5) (C 1 5) (C 2 5) (C 3 5) (C 4 5) := by
  have d := jacobi t.positive t.mirror {3,2,1,0} (i:=4) (j:=5)
    (by decide) (by decide) (by decide)
  have all : insert 4 (insert 5 ({3,2,1,0}:SetN 6)) = Finset.univ := by decide
  rw [all,vol_all] at d
  have p := vol_pos t.positive {3,2,1,0}
  rw [D6,← t.formula5,← t.formula5_5,← t.formulaMix,← t.formula4]
  rw [← d,Int.mul_ediv_cancel_left _ p.ne']

theorem quotient :
    D6 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) (C 0 5) (C 1 5) (C 2 5) (C 3 5) (C 4 5) /
      weight (shape (sizes f)) = (compressed (sizes f) C).det := by
  have pos := Finset.prod_pos (s:=Finset.univ) (fun i _ => count_positive t.sur i)
  rw [← t.formula6,moment_det]
  have w : weight (shape (sizes f)) = ∏ i, sizes f i := by rw [Fin.prod_univ_six];rfl
  rw [w,Int.mul_ediv_cancel_left _ pos.ne']

end Six29.Frame
