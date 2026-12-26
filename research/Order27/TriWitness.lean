import Order27.TriUnique

/-! # The third extremal matrix attains the exact bound -/
namespace Order27.Tri
open Matrix
open Forced (Core form)

def cutoff : ℚ := (4:ℚ)^26 * third

theorem shape_ok : Core shape := ⟨by decide,by decide⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

theorem own_form (i : Fin 3) : form shape (strips.col i) (strips.col i) = 1105/729 := by
  apply mul_left_cancel₀ shape_ok.z_pos.ne'
  rw [← Duo.diag_eq shape_ok (strips_ord i),strips_digits]
  fin_cases i <;> decide +kernel

theorem other_form (i j : Fin 3) (ij : i ≠ j) :
    form shape (strips.col i) (strips.col j) = 349/729 := by
  have c : form shape (strips.col i) (strips.col i) +
      4*form shape (strips.col j) (strips.col j) -
      4*form shape (strips.col i) (strips.col j) = 4129/729 := by
    apply mul_left_cancel₀ shape_ok.z_pos.ne'
    rw [← Duo.code_eq shape_ok (strips_ord i) (strips_ord j)]
    fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | decide +kernel
  linarith only [c,own_form i,own_form j]

def finalSchur : Three := Matrix.of fun i j => if i = j then 18578/729 else -1078/729

theorem schur_exact :
    last - stripsᵀ * (model 6 shape)⁻¹ * strips = finalSchur := by
  rw [Matrix.mul_assoc]
  ext i j
  change last i j - form shape (strips.col i) (strips.col j) = finalSchur i j
  by_cases e : i = j
  · subst j
    rw [own_form]
    norm_num [last,finalSchur]
  · rw [other_form i j e]
    norm_num [last,finalSchur,e]

theorem defect3_det : defect3.det = cutoff := by
  have a : (model 6 shape).det*4 = (4:ℚ)^24 * 161253039919757524992 :=
    shape_ok.det.trans (by decide +kernel)
  rw [defect3,corners,schur_det shape_ok.pd,schur_exact,det_fin_three]
  norm_num [finalSchur,cutoff,third] at a ⊢
  linarith only [a]

theorem schur_pos : finalSchur.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have nz : 0 < (v 0)^2 + (v 1)^2 + (v 2)^2 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i <;> simp only [Pi.zero_apply,Fin.zero_eta,Fin.reduceFinMk] <;>
      nlinarith only [h,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  norm_num [star_trivial,dotProduct,mulVec,Fin.sum_univ_three,finalSchur]
  linarith only [nz,sq_nonneg (v 0 - v 1),sq_nonneg (v 1 - v 2),sq_nonneg (v 2 - v 0)]

theorem defect3_relax : Relax 27 defect3 := by
  have h := (realization (h:=6) (by decide) shape_ok.valid shape_ok.small).1
  have sp (i j) : Residue (strips i j) := by
    rcases strips_ord j i with e|e
    · exact (show strips i j = -1 from e).symm ▸ minus_one
    · exact (show strips i j = 3 from e).symm ▸ three
  refine ⟨?_,?_,?_⟩
  · rw [defect3,corners,schur_pd shape_ok.pd,schur_exact]
    exact schur_pos
  · rintro (i|i)
    · exact h.diag i
    · change last i i = _
      simp [last]
  · rintro (i|i) (j|j) ne
    · exact h.off i j (fun e => ne (congrArg Sum.inl e))
    · exact sp i j
    · exact sp j i
    · have t : i ≠ j := fun e => ne (congrArg Sum.inr e)
      change Residue (last i j)
      simpa [last,t] using minus_one

end Order27.Tri
