import Order29.Rectangles
import Exact.Search

/-!
# Orienting a pair of Grams by the largest shifted-column class

One of the two Grams is always the smaller side (both may be).
This converts a pairwise obstruction into a one-sided catalogue test.
No equality between the lists of shifted-column class sizes is assumed.
-/
namespace Catalogue29
open Exact Exact.Fibre Matrix
abbrev I := Fin 29

def Smaller (G H : Sq 29) : Prop :=
  ∀ T, Class G 28 T → ∃ U, Class H 28 U ∧ T.card ≤ U.card

theorem total (G H : Sq 29) : Smaller G H ∨ Smaller H G := by
  by_cases h : Smaller G H
  · exact .inl h
  unfold Smaller at h
  push Not at h
  obtain ⟨T,t,b⟩ := h
  exact .inr fun U u => ⟨T,t,(b U u).le⟩

theorem Smaller.perm {G H : Sq 29} (sm : Smaller G H)
    (e : Equiv.Perm I) : Smaller (G.submatrix e e) H := by
  intro T c
  have f : Class G 28 (T.image e) := by
    intro i hi j hj l
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,v,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,rfl⟩ := e.surjective l
    simpa [shift] using c i u j v k
  obtain ⟨U,u,b⟩ := sm _ f
  rw [Finset.card_image_of_injective _ e.injective] at b
  exact ⟨U,u,b⟩

def Represents (L : List (Sq 29)) (G : Sq 29) : Prop :=
  ∃ e : Equiv.Perm I, G.submatrix e e ∈ L

def Rejects (L : List (Sq 29)) : Prop :=
  ∀ X : Sq 29, Signs X → Smaller (gram X) (gram Xᵀ) → gram X ∉ L

theorem Rejects.reordered {L : List (Sq 29)} (bad : Rejects L)
    {X : Sq 29} (s : Signs X) (sm : Smaller (gram X) (gram Xᵀ)) :
    ¬ Represents L (gram X) := by
  rintro ⟨e,he⟩
  let Y := X.submatrix e (Equiv.refl _)
  have g : gram Y = (gram X).submatrix e e := (reorder X e (Equiv.refl _)).1
  have h : gram Yᵀ = gram Xᵀ := (reorder X e (Equiv.refl _)).2.1
  have sy : Signs Y := fun i j => s _ _
  have sy' : Smaller (gram Y) (gram Yᵀ) := by rw [g,h];exact sm.perm e
  exact bad Y sy sy' (g.symm ▸ he)

theorem Rejects.pair {L : List (Sq 29)} (bad : Rejects L)
    {X : Sq 29} (s : Signs X) :
    ¬ (Represents L (gram X) ∧ Represents L (gram Xᵀ)) := by
  rintro ⟨g,h⟩
  rcases total (gram X) (gram Xᵀ) with sm|sm
  · exact bad.reordered s sm g
  exact bad.reordered (trans_sign s) (by rw [transpose_transpose];exact sm) h

def Coverage (L : List (Sq 29)) : Prop :=
  ∀ X : Sq 29, Signs X → Normal X → 1188957517256767569920 < X.det.natAbs →
    Smaller (gram X) (gram Xᵀ) → Represents L (gram X)

/-- The remaining assumption is generator coverage on just the smaller side. -/
theorem Rejects.optimal {L : List (Sq 29)} (bad : Rejects L) (h : Coverage L) :
    Optimal 29 1188957517256767569920 := by
  refine ⟨attained29,?_⟩
  intro X sx
  by_contra! big
  obtain ⟨Y,s,d,n⟩ := normalise ⟨14,rfl⟩ X sx
  rw [← d] at big
  rcases total (gram Y) (gram Yᵀ) with sm|sm
  · exact bad.reordered s sm (h Y s n big sm)
  have a : Smaller (gram Yᵀ) (gram Yᵀᵀ) := by rw [transpose_transpose];exact sm
  exact bad.reordered (trans_sign s) a
    (h Yᵀ (trans_sign s) (trans_normal n) (by rw [det_transpose];exact big) a)

end Catalogue29
