import Order27.FixedCorners
import Order27.DuoDepth

/-! # Deleting three vertices at a constrained maximum -/
namespace Order27.Tri
open Matrix
open Duo (TwoDeletion)
open Forced (Outside whole)
open Extensions (Orbit Ordinary OrdinaryMatrix)
variable {ι κ : Type} {G : Mat ι} {H : Mat κ}

def ThreeDeletion (G : Mat ι) :=
  ∃ e : Fin 3 ↪ ι, Clustered (G.submatrix (Subtype.val : Forced.Outside e → ι) Subtype.val)

theorem transport (o : Orbit G H) (a : TwoDeletion G) : TwoDeletion H := by
  obtain ⟨e,rfl⟩ := o
  obtain ⟨i,j,ij,c⟩ := a
  let f : Rest (e.symm i) (e.symm j) → Rest i j := fun k =>
    ⟨e k,fun h => k.property.1 ((e.symm_apply_apply k).symm.trans (congrArg _ h)),
      fun h => k.property.2 ((e.symm_apply_apply k).symm.trans (congrArg _ h))⟩
  refine ⟨e.symm i,e.symm j,e.symm.injective.ne ij,c.restrict (f:=f) ?_⟩
  intro k l h
  exact Subtype.ext (e.injective (congrArg Subtype.val h))

theorem cross {A : Mat ι} (n : ¬ TwoDeletion G)
    (two : TwoDeletion A) (same : ∃ i, front G i = front A i) : ThreeDeletion G := by
  obtain ⟨i,eq⟩ := same
  obtain ⟨j,k,jk,c⟩ := two
  have sub (u v) (a : u ≠ i) (b : v ≠ i) : G u v = A u v :=
    congrArg (fun M : Mat (Drop i) => M ⟨u,a⟩ ⟨v,b⟩) eq
  have ij : i ≠ j := by
    rintro rfl
    have h : core G i k = core A i k := by
      ext l m
      exact sub l m l.property.1 m.property.1
    exact n ⟨i,k,jk,h.symm ▸ c⟩
  have ik : i ≠ k := by
    rintro rfl
    have h : core G j i = core A j i := by
      ext l m
      exact sub l m l.property.2 m.property.2
    exact n ⟨j,i,jk,h.symm ▸ c⟩
  let e : Fin 3 ↪ ι := ⟨![i,j,k],by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (ij h).elim
    · exact (ik h).elim
    · exact (ij h.symm).elim
    · rfl
    · exact (jk h).elim
    · exact (ik h.symm).elim
    · exact (jk h.symm).elim
    · rfl⟩
  let f : Forced.Outside e → Rest j k := fun l => ⟨l,l.property 1,l.property 2⟩
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun x : Rest j k => x.val) h)
  refine ⟨e,?_⟩
  have h : G.submatrix (Subtype.val : Forced.Outside e → ι) Subtype.val =
      (core A j k).submatrix f f := by
    ext l m
    exact sub l m (l.property 0) (m.property 0)
  rw [h]
  exact c.restrict inj

variable [Fintype ι] [Fintype κ]

theorem two_of_principal (size : Fintype.card ι = 27) (s : Fintype.card κ = 25)
    {f : κ → ι} (inj : Function.Injective f) (c : Clustered (G.submatrix f f)) :
    TwoDeletion G := by
  classical
  let U := Finset.univ.image f
  have t : U.card = 25 := by
    unfold U
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,s]
  have r : (Finset.univ \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,size,t]
  obtain ⟨i,j,ij,h⟩ := Finset.card_eq_two.mp r
  have pre (a : Rest i j) : ∃ b, f b = a.val := by
    have u : a.val ∈ U := by
      by_contra bad
      have z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bad⟩
      rw [h,Finset.mem_insert,Finset.mem_singleton] at z
      exact z.elim a.property.1 a.property.2
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp u
    exact ⟨b,e⟩
  choose g hg using pre
  have gi : Function.Injective g := by
    intro a b ab
    exact Subtype.ext ((hg a).symm.trans ((congrArg f ab).trans (hg b)))
  refine ⟨i,j,ij,?_⟩
  have eq : core G i j = (G.submatrix f f).submatrix g g := by
    ext a b
    simp only [core,submatrix_apply,hg]
  rw [eq]
  exact c.restrict gi

end Order27.Tri
