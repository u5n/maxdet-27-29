import Order27.DuoCode
import Order27.DeletionCore

/-! # Principal deletions and two-point extensions -/
namespace Order27.Duo
open Matrix
open Extensions (Orbit Ordinary simple simple_compatible compatible_face)
open Four (OneDeletion)
variable {ι κ : Type} {G : Mat ι} {H : Mat κ} {x y : ι → ℚ} {L : List ℕ}

theorem transport (o : Orbit G H) (a : OneDeletion G) : OneDeletion H := by
  obtain ⟨e,rfl⟩ := o
  obtain ⟨i,c⟩ := a
  let f : Drop (e.symm i) → Drop i :=
    fun j => ⟨e j,fun h => j.property ((e.symm_apply_apply j).symm.trans (congrArg _ h))⟩
  refine ⟨e.symm i, c.restrict (f:=f) ?_⟩
  intro j k h
  exact Subtype.ext (e.injective (congrArg Subtype.val h))

def trim : Drop (Sum.inr 1 : ι ⊕ Fin 2) → ι ⊕ Unit :=
  fun k => Sum.map id (fun _ => ()) k.val

theorem trim_inj : Function.Injective (trim (ι:=ι)) := by
  rintro ⟨i|i,a⟩ ⟨j|j,b⟩ h
  · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj h))
  · cases h
  · cases h
  · fin_cases i <;> fin_cases j
    · rfl
    · exact (b rfl).elim
    · exact (a rfl).elim
    · rfl

theorem drop_second (t : ℚ) :
    front (pair G x y 27 t) (.inr 1) = (face G x 27).submatrix trim trim := by
  ext ⟨i|i,a⟩ ⟨j|j,b⟩
  · rfl
  · fin_cases j
    · rfl
    · exact (b rfl).elim
  · fin_cases i
    · rfl
    · exact (a rfl).elim
  · fin_cases i <;> fin_cases j
    · rfl
    · exact (b rfl).elim
    · exact (a rfl).elim
    · rfl

theorem via_first {u : Fin L.sum → ℚ} (p : Forced.Core L)
    (c : Clustered (model 6 L)) (a : Ordinary u)
    (s : simple L (Extensions.digits L u) = true) (v : Fin L.sum → ℚ) (t : ℚ) :
    OneDeletion (pair (model 6 L) u v 27 t) := by
  refine ⟨.inr 1,?_⟩
  rw [drop_second]
  exact (compatible_face p.pd c a (simple_compatible a s)).restrict trim_inj

theorem via_second {v : Fin L.sum → ℚ} (p : Forced.Core L)
    (c : Clustered (model 6 L)) (a : Ordinary v)
    (s : simple L (Extensions.digits L v) = true) (u : Fin L.sum → ℚ) (t : ℚ) :
    OneDeletion (pair (model 6 L) u v 27 t) :=
  transport (pair_swap _ _ _ _) (via_first p c a s u t)

def TwoDeletion (G : Mat ι) := ∃ i j, i ≠ j ∧ Clustered (core G i j)

theorem crossed {A : Mat ι} (n : ¬ OneDeletion G)
    (one : OneDeletion A) (same : ∃ i, front G i = front A i) : TwoDeletion G := by
  obtain ⟨i,eq⟩ := same
  obtain ⟨j,c⟩ := one
  have ij : i ≠ j := by
    rintro rfl
    exact n ⟨i,eq.symm ▸ c⟩
  let f : Rest i j → Drop j := fun k => ⟨k,k.property.2⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (congrArg (fun k : Drop j => k.val) e)
  refine ⟨i,j,ij,?_⟩
  have e : core G i j = core A i j := by
    ext k l
    exact congrArg (fun M : Mat (Drop i) => M ⟨k,k.property.1⟩ ⟨l,l.property.1⟩) eq
  rw [e]
  exact c.restrict inj

end Order27.Duo
