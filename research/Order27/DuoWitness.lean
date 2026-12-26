import Order27.DuoBinding

/-! # The matrix missing two edges is an admissible witness -/
namespace Order27.Duo
open Matrix
open Forced (P M d z form Core)
open Four (OneDeletion)

def cutoff : ℚ := (4:ℚ)^26*second

theorem shape_ok : Core shape := ⟨by decide,by decide⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

theorem west_form : form shape west west = 1577/999 := by
  apply mul_left_cancel₀ shape_ok.z_pos.ne'
  rw [← diag_eq shape_ok west_ok]
  decide +kernel

theorem east_form : form shape east east = 1577/999 := by
  apply mul_left_cancel₀ shape_ok.z_pos.ne'
  rw [← diag_eq shape_ok east_ok]
  decide +kernel

theorem cross_form : form shape west east = 541/999 := by
  have c : form shape west west + 4*form shape east east - 4*form shape west east =
      1907/333 := by
    apply mul_left_cancel₀ shape_ok.z_pos.ne'
    rw [← code_eq shape_ok west_ok east_ok]
    decide +kernel
  linarith only [c,west_form,east_form]

theorem defect2_det : defect2.det = cutoff := by
  have a : (model 6 shape).det*4 = (4:ℚ)^25 * 1031223144178202443776 :=
    shape_ok.det.trans (by decide +kernel)
  have hw := west_form
  have he := east_form
  have hc := cross_form
  unfold form at hw he hc
  rw [defect2,pair_det shape_ok.pd,score,hw,he,hc]
  norm_num [cutoff,second] at a ⊢
  linarith only [a]

theorem shape_relax : Relax 27 (model 6 shape) :=
  (realization (h:=6) (by decide) shape_ok.valid shape_ok.small).1

theorem defect2_relax : Relax 27 defect2 := by
  have l (x : Fin shape.sum → ℚ) (h : Extensions.Ordinary x) (k) : Residue (x k) := by
    rcases h k with e|e
    · rw [e];exact minus_one
    · rw [e];exact three
  apply relax_pair shape_relax (l _ west_ok) (l _ east_ok) minus_one
  have hw := west_form
  have he := east_form
  have hc := cross_form
  unfold form at hw he hc
  apply pair_pd shape_ok.pd
  · rw [hw];norm_num
  · rw [score,hw,he,hc];norm_num

theorem obstruction {ι : Type} {G : Mat ι} {i j k : ι}
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (edge : G i j = 3) (bad : G k i ≠ G k j)
    {l : ι} (c : Clustered (front G l)) : l = i ∨ l = j ∨ l = k := by
  by_contra h
  push Not at h
  exact bad (c.twins ⟨i,Ne.symm h.1⟩ ⟨j,Ne.symm h.2.1⟩
    (fun e => ij (congrArg Subtype.val e)) edge ⟨k,Ne.symm h.2.2⟩
    (fun e => ki (congrArg Subtype.val e)) (fun e => kj (congrArg Subtype.val e)))

theorem defect2_deep : ¬ OneDeletion defect2 := by
  rintro ⟨i,h⟩
  have a := obstruction (i:=Sum.inl (⟨19,by decide⟩:Fin shape.sum)) (j:=Sum.inr 0) (k:=Sum.inl ⟨21,by decide⟩)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h
  have b := obstruction (i:=Sum.inl (⟨22,by decide⟩:Fin shape.sum)) (j:=Sum.inr 1) (k:=Sum.inl ⟨24,by decide⟩)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h
  rcases a with rfl|rfl|rfl <;> exact (by revert b;decide +kernel)

end Order27.Duo
