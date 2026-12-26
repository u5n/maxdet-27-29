import Archive27.Catalogue
import Archive27.Database

/-!
# Classification of the finite order-27 archive

The list below has the same indices and Gram entries as order27.txt.gz.
The comparison with bytes outside Lean is performed by verify_inputs.py.
No assertion of global search coverage is part of the classification.
-/

namespace Archive27

open Matrix
open Exact (Sq Signs gram)

def archive : Catalogue := makeCatalogue checked

section Metadata
set_option maxHeartbeats 500000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked_length : checked.length = 3867 := by decide +kernel

theorem indices : archive.map Prod.fst = List.range 3868 := by decide +kernel

theorem archive_length : archive.length = 3868 := by
  simpa only [List.length_map,List.length_range] using congrArg List.length indices

theorem skip_winner : ∀ c ∈ checked, c.val.index ≠ 2761 := by
  have h : checked.all (fun c => c.val.index != 2761) = true := by decide +kernel
  simpa only [List.all_eq_true,bne_iff_ne] using h

/-- Counts refer to the *labels* of the excluded rows. -/
theorem label_counts :
    (checked.filter (fun c => 198087192576 < c.val.root)).length = 3479 ∧
    (checked.filter (fun c => 198087192576 = c.val.root)).length = 388 := by
  decide +kernel

theorem method_counts :
    (checked.filter (fun c => c.val.kind = 0)).length = 1228 ∧
    (checked.filter (fun c => c.val.kind = 1)).length = 2638 ∧
    (checked.filter (fun c => c.val.kind = 2)).map (fun c => c.val.index) = [3198] := by
  decide +kernel

theorem grid_total :
    (checked.map (fun c => count c.val.shape)).sum = 3030565200 := by decide +kernel

end Metadata

theorem long_enough : 2761 ≤ checked.length := by rw [checked_length];decide

theorem winner_member : (2761,winner) ∈ archive :=
  (mem_catalogue long_enough).mpr (.inl ⟨rfl,rfl⟩)

/-- Exactly one record in the finite list is realized by a sign matrix. -/
theorem classify {i : ℕ} {G : Sq 27} (hm : (i,G) ∈ archive) :
    (∃ X : Sq 27, Signs X ∧ gram X = G) ↔ i = 2761 :=
  classify_catalogue long_enough skip_winner hm

theorem classify_permuted {i : ℕ} {G : Sq 27} (hm : (i,G) ∈ archive)
    (σ : Equiv.Perm (Fin 27)) :
    (∃ X : Sq 27, Signs X ∧ gram X = G.submatrix σ σ) ↔ i = 2761 :=
  (realize_permuted σ).trans (classify hm)

theorem listed {X : Sq 27} (s : Signs X) (h : Listed archive (gram X)) :
    X.det.natAbs = 13293406466724593664 ∧
    ∃ σ : Equiv.Perm (Fin 27), gram X = winner.submatrix σ σ :=
  listed_catalogue long_enough s h

/-- Any strict improvement would necessarily avoid the archive on *both*
    sides, including all simultaneous permutations of each Gram. -/
theorem strict_avoids_both {X : Sq 27} (s : Signs X)
    (big : 13293406466724593664 < X.det.natAbs) :
    ¬ Listed archive (gram X) ∧ ¬ Listed archive (gram Xᵀ) := by
  refine ⟨fun h => big.ne (listed s h).1.symm, fun h => ?_⟩
  have e := (listed (Exact.trans_sign s) h).1
  rw [Matrix.det_transpose] at e
  exact big.ne e.symm

/-- A sufficient coverage condition in the terminology of the supplement.
    This proposition has not been proved for the global search. -/
def Coverage : Prop :=
  Exact.Covers 27 198087192576 (fun _ G => Listed archive G)

theorem optimal_of_coverage (full : Coverage) : Exact.Optimal 27 13293406466724593664 := by
  refine ⟨⟨witness,witness_signs,witness_det⟩,?_⟩
  intro X s
  by_contra! big
  obtain ⟨Y,t,e,norm⟩ := Exact.normalise (by decide) X s
  rw [← e] at big
  obtain ⟨k,hk,d⟩ := Exact.step_above t 198087192576 big
  have nz : Y.det ≠ 0 := by intro z;rw [z] at big;omega
  have c := Exact.candidate t norm nz
  rw [d] at c
  exact (strict_avoids_both t big).1 (full k hk _ c)

#print axioms indices
#print axioms label_counts
#print axioms method_counts
#print axioms grid_total
#print axioms classify
#print axioms classify_permuted
#print axioms listed
#print axioms strict_avoids_both
#print axioms optimal_of_coverage

end Archive27
