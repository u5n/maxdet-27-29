import Order27.TriDepth
import Order27.TriSchur
import Order27.TriColumns

/-! # The canonical order-24 core and its three adjoining columns -/
namespace Order27.Tri
open Matrix
open Extensions (OrdinaryMatrix Ordinary Orbit simple_compatible compatible_face)
open Forced (Core whole)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem canonical_three (p : High G) (ord : OrdinaryMatrix G) (three : ThreeDeletion G) :
    ∃ (L : List ℕ) (X : Panels L) (F : Three), Core L ∧ L.sum = 24 ∧
      Clustered (model 6 L) ∧ (∀ i, Ordinary (X.col i)) ∧
      (∀ i, F i i = 27) ∧ OrdinaryMatrix F ∧ Orbit G (corners L X F) := by
  obtain ⟨e,c⟩ := three
  have hs := (Fintype.card_congr (whole e)).trans p.size
  rw [Fintype.card_sum,Fintype.card_fin] at hs
  have m : Fintype.card (Forced.Outside e) = 24 := by omega
  have t : Fintype.card (Forced.Outside e) ≤ 4*6+3 := m.trans_le (by decide)
  obtain ⟨L,v,s,⟨f,perm⟩,_⟩ := clustered_model (h:=6) (by decide)
    (p.toRelax.restrict Subtype.val_injective) c t
  have cl := (show Orbit _ (model 6 L) from ⟨f,perm⟩).clustered c
  let u := (Equiv.sumCongr f (Equiv.refl (Fin 3))).trans (whole e)
  let X := G.submatrix (fun i => (f i).val) e
  have eq : G.submatrix u u = corners L X (G.submatrix e e) := by
    ext (i|i) (j|j)
    · exact congrArg (fun m : Mat (Fin L.sum) => m i j) perm
    · rfl
    · exact mirror p.pd (e i) (f j)
    · rfl
  exact ⟨L,X,_,⟨by simpa only [s] using v,s.trans_le t⟩,s.trans m,cl,
    fun i j => ord _ _ ((f j).property i),fun i => p.diag (e i),
    fun i j ij => ord (e i) (e j) (e.injective.ne ij),u,eq⟩

variable {L : List ℕ} {X : Panels L} {F : Three}

theorem active_all (c : Core L) (size : L.sum = 24)
    (cl : Clustered (model 6 L)) (o : ∀ i, Ordinary (X.col i)) (diag : ∀ i, F i i = 27)
    (pd : (corners L X F).PosDef) (two : ¬ Duo.TwoDeletion (corners L X F)) :
    ∀ i, Active L (X.col i) := by
  intro i
  let f : Fin L.sum ⊕ Unit → Fin L.sum ⊕ Fin 3 := Sum.map id (fun _ => i)
  have inj : Function.Injective f := by
    rintro (u|⟨⟩) (v|⟨⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · rfl
  have eq : (corners L X F).submatrix f f = face (model 6 L) (X.col i) 27 := by
    ext (u|⟨⟩) (v|⟨⟩)
    · rfl
    · rfl
    · rfl
    · exact diag i
  have h := pd.submatrix inj
  rw [eq] at h
  refine ⟨c,o i,sub_pos.mp ((face_pd c.pd _ _).mp h),?_⟩
  apply Bool.eq_false_iff.mpr
  intro s
  apply two
  apply two_of_principal (by simp [size]) (by simp [size]) inj
  rw [eq]
  exact compatible_face c.pd cl (o i) (simple_compatible (o i) s)

theorem recorner (X : Panels L) (F : Three) (e : Equiv.Perm (Fin 3)) :
    Orbit (corners L X F) (corners L (X.submatrix id e) (F.submatrix e e)) := by
  refine ⟨Equiv.sumCongr (Equiv.refl _) e,?_⟩
  ext (i|i) (j|j) <;> rfl

end Order27.Tri
