import Joint.Sum
import Order29.Residual

/-!
# Unconditional joint constraints

At the record, the sum of two multiplicities cannot exceed 40.
The endpoint requires both sizes between 18 and 22. The external
generation and separation needed for the sharper 36 are not used.
-/
namespace Joint
open Exact Matrix Fibre Overlap

variable {X : Sq 29} {F T : SetN 29}

private theorem large_side (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (big : 21 ≤ F.card) (sum : 40 ≤ F.card + T.card) :
    F.card + T.card ≤ 40 ∧ 18 ≤ T.card := by
  have a := cardinality F
  have b := Pivot.twenty_one_other s n high hf ht big
  have m := Pivot.mixed_bound s n high hf ht big (by omega)
  have r : 28 * ((F.card:ℤ) + T.card + 5) ≤ 868 + F.card * (T.card:ℤ) := by
    exact_mod_cast m
  have z : 0 ≤ ((F.card:ℤ)-19)*(19-(T.card:ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have bound : F.card + T.card ≤ 40 := by
    by_contra! h
    have h' : 41 ≤ (F.card:ℤ)+T.card := by omega
    linarith only [r,z,h']
  refine ⟨bound,?_⟩
  by_contra! h
  have v : 0 ≤ ((F.card:ℤ)-17)*(17-(T.card:ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have h' : 40 ≤ (F.card:ℤ)+T.card := by omega
  linarith only [r,v,h']

theorem universal (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T) :
    F.card + T.card ≤ 40 ∧
     (F.card + T.card = 40 → 18 ≤ F.card ∧ F.card ≤ 22 ∧ 18 ≤ T.card ∧ T.card ≤ 22) := by
  by_cases a : 40 ≤ F.card + T.card
  · by_cases b : 21 ≤ F.card
    · have := large_side s n high hf ht b a
      omega
    by_cases c : 21 ≤ T.card
    · have := large_side (trans_sign s) (trans_normal n) (by rwa [det_transpose])
        ht (T:=F) (by rwa [transpose_transpose]) c (by omega)
      omega
    omega
  omega

theorem total_discrete (s : Signs X) (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (large : 35 ≤ F.card + T.card) :
    4 ≤ rank29 X ∧ rank29 X ≤ 6 ∧ Energy.defect X ≤ 64 ∧
      ∃ q : ℕ, 320 ≤ q ∧ q < 343 ∧ X.det.natAbs = 2^28 * q * 7^12 := by
  have r := total_six s hf ht large
  refine ⟨Tetra.at_least_four s high,r,Energy.budget29 s high,?_⟩
  obtain ⟨q,u⟩ := rank_six s r
  have z := Upper29.strict X s
  rw [u] at high z
  exact ⟨q,by omega,by omega,by rw [u];ring⟩

theorem at_thirty_eight (s : Signs X)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (large : 38 ≤ F.card + T.card) : rank29 X ≤ 5 := by
  have a := cardinality F
  have b := cardinality T
  have k := smaller s hf ht (show 0 < F.card by omega) (show 0 < T.card by omega) le_rfl le_rfl
  have h : 28 * ((F.card:ℤ) + T.card + rank29 X) ≤ 868 + F.card * (T.card:ℤ) := by
    exact_mod_cast k
  by_contra! r
  have z : 6 ≤ (rank29 X:ℤ) := by omega
  have m : 0 ≤ ((F.card:ℤ)+T.card-38)*(74-((F.card:ℤ)+T.card)) :=
    mul_nonneg (by omega) (by omega)
  linarith only [z,m,h,sq_nonneg ((F.card:ℤ)-T.card)]

#check universal
#check total_discrete
#check at_thirty_eight
#print axioms universal
#print axioms total_discrete
#print axioms at_thirty_eight
end Joint
