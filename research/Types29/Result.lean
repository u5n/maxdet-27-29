import Types29.Funnel
import Types29.Equality
import Archive29.FiveReject
import Archive29.Solomon

/-!
# Exact order-29 optimum with at most five distinct shifted Gram rows

The condition can hold on either side. The equality classification
covers the normalized Grams and the two arrays of block sums. It
does not assert uniqueness of the sign matrix realizing these data.
-/
namespace Types29
open Exact Matrix
variable {X : Sq 29}

def Few (X : Sq 29) : Prop :=
  rowCount (gram X) ≤ 5 ∨ rowCount (gram Xᵀ) ≤ 5

theorem classified (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (small : rowCount (gram X) ≤ 5) :
    ∃ f g : I → J, SolomonFrame X f g := by
  obtain ⟨f,C,h⟩ := frame s n (by omega) small
  rcases h.four high with a|b|c|d
  · exact ⟨f,frame320 a n.2⟩
  · exact False.elim (reject323 b)
  · exact False.elim (reject328 c)
  · exact False.elim (reject335 d)

theorem rigidity (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) (small : Few X) :
    ∃ f g : I → J, SolomonFrame X f g := by
  rcases small with a|a
  · exact classified s n high a
  obtain ⟨_,g,t⟩ := classified (trans_sign s) (trans_normal n) (by rw [det_transpose];exact high) a
  have row := t.cols
  rw [transpose_transpose] at row
  exact ⟨g,frame320 row n.2⟩

theorem bound (s : Signs X) (n : Normal X) (small : Few X) :
    X.det.natAbs ≤ 1188957517256767569920 := by
  by_contra! gt
  obtain ⟨_,_,t⟩ := rigidity s n gt.le small
  exact gt.ne t.rows.value.symm

theorem precise (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Few X ↔ X.det.natAbs = 1188957517256767569920 ∧
      rowCount (gram X) = 5 ∧ rowCount (gram Xᵀ) = 5 ∧
      ∃ f g : I → J, SolomonFrame X f g := by
  constructor
  · intro small
    obtain ⟨f,g,t⟩ := rigidity s n high small
    exact ⟨t.rows.value,t.rows.five,t.cols.five,f,g,t⟩
  · rintro ⟨_,e,_⟩
    exact Or.inl e.le

theorem sharp :
    (∀ X : Sq 29, Signs X → Normal X → Few X → X.det.natAbs ≤ 1188957517256767569920) ∧
    (∃ X : Sq 29, Signs X ∧ Normal X ∧ rowCount (gram X) = 5 ∧
      rowCount (gram Xᵀ) = 5 ∧ X.det.natAbs = 1188957517256767569920) := by
  obtain ⟨_,h⟩ := opposite320 Witness.model Witness.normal.2
  exact ⟨fun _ => bound, Witness.X,Witness.model.signs,Witness.normal,
    Witness.model.five,h.five,Witness.model.value⟩

theorem beyond (s : Signs X) (n : Normal X) (gt : 1188957517256767569920 < X.det.natAbs) :
    6 ≤ rowCount (gram X) ∧ 6 ≤ rowCount (gram Xᵀ) :=
  ⟨Nat.lt_of_not_ge (fun q => gt.not_ge (bound s n (.inl q))),
   Nat.lt_of_not_ge (fun q => gt.not_ge (bound s n (.inr q)))⟩

#check sharp
#check rigidity
#print axioms sharp
#print axioms rigidity
#print axioms precise
#print axioms beyond
end Types29
