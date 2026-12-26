import Archive27.Paths
import Archive27.Distinct

/-!
# Exact classification of the trailing 6 by 6 corners

The ambient matrices have order 27 and both Grams in the 7+7+7+6
orientation. The seventeen codes are all attained in one family of
closed quadruple switches. Equal codes are equivalent as corners.
Different codes cannot be related even by signed permutations of the
two full matrices. We do not claim a classification of full matrices.
-/

namespace Archive27.Contrast.Corner
open Matrix
open Exact (Sq Signs gram)

theorem realize {c : Code} (mem : c ∈ types) :
    ∃ Y : Sq 27, Switch.Reach Switch.seed Y ∧ Model Y false ∧
      Y.det.natAbs = 13293406466724593664 ∧ code Y = c := by
  obtain ⟨Y,path,e⟩ := Switch.produced mem
  have m := path.preserves Switch.seed_model
  exact ⟨Y,path,m,winner_det m.rows,e⟩

theorem membership (c : Code) :
    c ∈ types ↔ ∃ (Y : Sq 27) (o : Bool), Model Y o ∧ code Y = c := by
  constructor
  · intro mem
    obtain ⟨Y,_,m,_,e⟩ := realize mem
    exact ⟨Y,false,m,e⟩
  · rintro ⟨Y,o,m,rfl⟩
    exact classified m

/-- Every corner in the model has a representative reachable from the
    same generator. The switch path here ends at a representative sharing
    the corner, without asserting reachability of the original matrix. -/
theorem representative {Y : Sq 27} {o : Bool} (m : Model Y o) :
    ∃ Z : Sq 27, Switch.Reach Switch.seed Z ∧ Model Z false ∧ Equivalent Y Z := by
  obtain ⟨Z,path,n,_,e⟩ := realize (classified m)
  exact ⟨Z,path,n,same_code m n e.symm⟩

theorem classes :
    types.length = 17 ∧ types.Nodup ∧
    (∀ c : Code, c ∈ types ↔ ∃ (Y : Sq 27) (o : Bool), Model Y o ∧ code Y = c) ∧
    (∀ {Y Z : Sq 27} {o p : Bool}, Model Y o → Model Z p →
      (Equivalent Y Z ↔ code Y = code Z)) :=
  ⟨seventeen.1,seventeen.2,membership,fun m n => equivalent_iff m n⟩

/-- Seventeen pairwise inequivalent sign matrices with the same two Grams
    and the same absolute determinant. Both arbitrary row/column permutations
    and independent signs on the rows and columns are allowed. -/
theorem distinct_examples :
    ∃ f : {c : Code // c ∈ types} → Sq 27,
      (∀ c, Switch.Reach Switch.seed (f c) ∧ Model (f c) false ∧
        (f c).det.natAbs = 13293406466724593664 ∧ code (f c) = c.val) ∧
      ∀ c d, c ≠ d → ¬ SignedEquivalent (f c) (f d) := by
  choose f hf using fun c : {c : Code // c ∈ types} => realize c.property
  refine ⟨f,hf,?_⟩
  intro c d ne e
  have t := signed_invariant (hf c).2.1 (hf d).2.1 e
  rw [(hf c).2.2.2,(hf d).2.2.2] at t
  exact ne (Subtype.ext t)

#print axioms realize
#print axioms classes
#print axioms representative
#print axioms distinct_examples

end Archive27.Contrast.Corner
