import Archive27.Signatures
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# The opposite Gram is forced by one side

Each signature has one coordinate of absolute value seven, except for the
distinguished type whose three coordinates all have absolute value seven.
The diagonal moments give the exact multiplicities, hence a permutation
identifying the opposite Gram with the same 7+7+7+6 model.
-/

namespace Archive27

open Matrix Finset
open Exact (Sq Signs gram)

def Standard (G : Sq 27) : Prop :=
  ∃ σ : Equiv.Perm (Fin 27), G = winner.submatrix σ σ

namespace Contrast

def slot (j : Fin 27) : Fin 4 := ⟨j.val / 7,by omega⟩

def multiplicity (p : Fin 27 → Fin 4) (k : Fin 4) : ℤ :=
  ∑ j, if p j = k then 1 else 0

theorem mult_total (p : Fin 27 → Fin 4) :
    multiplicity p 0 + multiplicity p 1 + multiplicity p 2 + multiplicity p 3 = 27 := by
  have split : ∀ k : Fin 4, (if k = 0 then (1:ℤ) else 0) +
      (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) +
      (if k = 3 then 1 else 0) = 1 := by decide +kernel
  simp only [multiplicity,← Finset.sum_add_distrib,split]
  simp

variable {X : Sq 27}

theorem axis_count (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (hg : gram X = winner)
    (i : Fin 3) : multiplicity (color X) i.castSucc + multiplicity (color X) 3 = 13 := by
  have m :
      651 = 27 + 48*multiplicity (color X) i.castSucc + 48*multiplicity (color X) 3 := by
    calc
      _ = ∑ j, signature X j i * signature X j i := (axis_moment hg i).symm
      _ = ∑ j, (1 + 48 * (if color X j = i.castSucc then 1 else 0) +
          48 * (if color X j = 3 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [decode s h hg j]
        exact axis_table _ _
      _ = _ := by
        simp only [multiplicity,Finset.sum_add_distrib,Finset.mul_sum]
        simp
  omega

theorem distribution (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (hg : gram X = winner)
    (k : Fin 4) :
    multiplicity (color X) k = if k = 3 then 6 else 7 := by
  have cnt := mult_total (color X)
  have h₀ : multiplicity (color X) 0 + multiplicity (color X) 3 = 13 :=
    axis_count s h hg 0
  have h₁ : multiplicity (color X) 1 + multiplicity (color X) 3 = 13 :=
    axis_count s h hg 1
  have h₂ : multiplicity (color X) 2 + multiplicity (color X) 3 = 13 :=
    axis_count s h hg 2
  fin_cases k <;> norm_num <;> omega

theorem card_mult (p : Fin 27 → Fin 4) (k : Fin 4) :
    (Fintype.card {j // p j = k} : ℤ) = multiplicity p k := by
  rw [Fintype.card_subtype]
  simp [multiplicity]

theorem order_classes (p : Fin 27 → Fin 4)
    (counts : ∀ k, multiplicity p k = if k = 3 then 6 else 7) :
    ∃ σ : Equiv.Perm (Fin 27), ∀ j, p j = slot (σ j) := by
  have expected : ∀ k, multiplicity slot k = if k = 3 then 6 else 7 := by decide +kernel
  have size (k : Fin 4) : Fintype.card {j // p j = k} = Fintype.card {j // slot j = k} := by
    apply Nat.cast_injective (R := ℤ)
    rw [card_mult,card_mult,counts,expected]
  let e (k : Fin 4) : {j // p j = k} ≃ {j // slot j = k} :=
    Fintype.equivOfCardEq (size k)
  let σ := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv slot))
  exact ⟨σ,fun j => (e (p j) ⟨j,rfl⟩).property.symm⟩

/-- The contrast columns have a common cyclic orientation, and the same
    permutation puts both the contrasts and the column Gram in normal form. -/
theorem oriented (s : Signs X) (h : ∀ j, ∏ i, X i j = 1) (hg : gram X = winner) :
    ∃ (σ : Equiv.Perm (Fin 27)) (o : Bool),
      gram Xᵀ = winner.submatrix σ σ ∧
      ∀ j, signature X j = recipe o (slot (σ j)) := by
  obtain ⟨σ,e⟩ := order_classes (color X) (distribution s h hg)
  obtain ⟨o,r⟩ := common_parity s h hg
  refine ⟨σ,o,?_,fun j => (r j).trans (congrArg (recipe o) (e j))⟩
  ext i j
  rw [(pairs s h hg i j).1,Matrix.submatrix_apply,winner,Matrix.of_apply]
  have l : color X i = color X j ↔ (σ i).val / 7 = (σ j).val / 7 := by
    rw [e,e,Fin.ext_iff]
    rfl
  simp only [l,σ.injective.eq_iff]

end Contrast

theorem opposite_standard {X : Sq 27} (s : Signs X) (h : ∀ j, ∏ i, X i j = 1)
    (left : Standard (gram X)) : Standard (gram Xᵀ) := by
  obtain ⟨σ,hg⟩ := left
  let Y := X.submatrix σ.symm id
  have t : Signs Y := fun i j => s (σ.symm i) j
  have m (j : Fin 27) : ∏ i, Y i j = 1 :=
    (Equiv.prod_comp σ.symm (fun i => X i j)).trans (h j)
  have a : gram Y = winner := by
    have e : gram Y = (gram X).submatrix σ.symm σ.symm := by
      ext i j
      rw [gram,gram,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
      rfl
    rw [e,hg]
    ext i j
    simp
  have b : gram Yᵀ = gram Xᵀ := by
    ext i j
    rw [Exact.gram_entry,Exact.gram_entry]
    exact Equiv.sum_comp σ.symm (fun k => X k i * X k j)
  obtain ⟨τ,_,e,_⟩ := Contrast.oriented t m a
  exact ⟨τ,b.symm.trans e⟩

#print axioms Contrast.oriented
#print axioms opposite_standard

end Archive27
