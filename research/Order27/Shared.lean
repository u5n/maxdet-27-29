import Order27.SharedBound
import Order27.Stability

/-! # Two negative exceptions sharing a vertex are impossible -/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Mat ι}
  {L : List ℕ} {x y z : Fin L.sum → ℚ} {t : ℚ}

def leaf (x : ι → ℚ) : ι ⊕ Unit → ℚ := Sum.elim x (fun _ => -5)

def double : Fin 2 ≃ Unit ⊕ Unit :=
  ⟨![.inl (),.inr ()],Sum.elim (fun _ => 0) (fun _ => 1),
    by intro i; fin_cases i <;> rfl, by rintro (⟨⟩|⟨⟩) <;> rfl⟩

theorem leaf_det (b : B.PosDef) (v w : ι → ℚ) (p : (face B v 27).PosDef) :
    (face B v 27).det * (short - q (face B v 27) (leaf w) (leaf w)) =
      B.det * triangle (q B v v) (q B w w) (q B v w) := by
  let e := (Equiv.sumCongr (Equiv.refl ι) double).trans (Equiv.sumAssoc ι Unit Unit).symm
  have eq : (face (face B v 27) (leaf w) short).submatrix e e =
      fromBlocks B (panel v w) (panel v w)ᵀ (corner 27 (-5) short) := by
    ext (i|i) (j|j)
    · rfl
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
  have sch : corner 27 (-5) short - (panel v w)ᵀ * B⁻¹ * panel v w =
      corner (27-q B v v) (-5-q B v w) (short-q B w w) := by
    rw [Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact congrArg (-5 - ·) (q_symm b w v)
    · rfl
  rw [← face_det p,← det_submatrix_equiv_self e,eq,schur_det b,sch,det_fin_two]
  change B.det * ((27-q B v v)*(short-q B w w)-(-5-q B v w)*(-5-q B v w)) = _
  unfold triangle
  ring

theorem leaf_cap (c : Core L) (size : L.sum = 24)
    (hx : Ordinary x) (hy : Ordinary y) (p : (face (model 6 L) x 27).PosDef)
    (s : ℚ) (pos : 0 < s) (cap : s ≤ 1304/27 * (short -
      q (face (model 6 L) x 27) (leaf y) (leaf y))) :
    (face (model 6 L) x 27).det * s < (4:ℚ)^26 * R^2 := by
  have h := mul_le_mul_of_nonneg_left cap p.det_pos.le
  rw [mul_left_comm,leaf_det c.pd x y p] at h
  have ge := (mul_pos p.det_pos pos).trans_le h
  have gt : 0 < triangle (form L x x) (form L y y) (form L x y) :=
    pos_of_mul_pos_right (pos_of_mul_pos_right ge (by norm_num)) c.pd.det_pos.le
  have hi := c.shared_upper size hx hy (sub_pos.mp ((face_pd c.pd x 27).mp p)) gt
  have v := c.det
  rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at v
  apply h.trans_lt
  norm_num [R,floor] at hi ⊢
  unfold form at hi
  linarith only [hi,congrArg (· * triangle (q (model 6 L) x x)
    (q (model 6 L) y y) (q (model 6 L) x y)) v]

theorem leaf_impossible (c : Core L) (size : L.sum = 24) (hx : Ordinary x)
    (hy : Ordinary y) (hz : Ordinary z) (letters : t = -1 ∨ t = 3)
    (p : High (pair (face (model 6 L) x 27) (leaf y) (leaf z) 27 t)) : False := by
  let C := face (model 6 L) x 27
  have r : Relax 27 C := p.toRelax.restrict Sum.inl_injective
  have f := high_frame r p
  have ge := p.raw
  rw [pair_det r.pd] at ge
  have pos := (pair_data r.pd p.pd).2.2
  have s := coord_cs r.pd (leaf y + leaf z) (.inr ())
  rw [q_add r.pd] at s
  change (-5 + -5 : ℚ)^2 ≤ 27*(q C (leaf y) (leaf y) + q C (leaf z) (leaf z) +
    2*q C (leaf y) (leaf z)) at s
  rcases two_leaves f (by linarith only [s]) letters with h|h
  · exact ge.not_gt (leaf_cap c size hx hy r.pd _ pos h)
  · exact ge.not_gt (leaf_cap c size hx hz r.pd _ pos h)

abbrev ThreePts := Unit ⊕ Fin 2

theorem two_shared (c : Core L) (size : L.sum = 24)
    {X : Matrix (Fin L.sum) ThreePts ℚ} {F : Mat ThreePts}
    (ordinary : ∀ k, Ordinary (X.col k))
    (p : High (fromBlocks (model 6 L) X Xᵀ F))
    (left : F (.inl ()) (.inr 0) = -5)
    (right : F (.inl ()) (.inr 1) = -5)
    (cross : F (.inr 0) (.inr 1) = -1 ∨ F (.inr 0) (.inr 1) = 3) : False := by
  let x := X.col (.inl ())
  let y := X.col (.inr 0)
  let z := X.col (.inr 1)
  let e := Equiv.sumAssoc (Fin L.sum) Unit (Fin 2)
  have diag (i) : F i i = 27 := p.diag (.inr i)
  have symm (i j) : F i j = F j i := mirror p.pd (.inr i) (.inr j)
  have eq : (fromBlocks (model 6 L) X Xᵀ F).submatrix e e =
      pair (face (model 6 L) x 27) (leaf y) (leaf z) 27 (F (.inr 0) (.inr 1)) := by
    ext ((i|⟨⟩)|i) ((j|⟨⟩)|j)
    · rfl
    · rfl
    · fin_cases j <;> rfl
    · rfl
    · exact diag _
    · fin_cases j
      · exact left
      · exact right
    · fin_cases i <;> rfl
    · fin_cases i
      · exact (symm _ _).trans left
      · exact (symm _ _).trans right
    · fin_cases i <;> fin_cases j
      · exact diag _
      · rfl
      · exact symm _ _
      · exact diag _
  have h := p.reindex e
  rw [eq] at h
  exact leaf_impossible c size (ordinary _) (ordinary _) (ordinary _) cross h

end Order27.Forced
