import Order27.DeletionCore
import Order27.AllCertified
import Order27.CheckedWalk

/-! # Complete one-deletion classification at the Tamura threshold

The arithmetic walk is proved by kernel reduction in the Walk files.
Every surviving non-target label is transported to an actual matrix
exclusion. No coverage premise for the archive enters this theorem.
-/
namespace Order27.Four
open Matrix
open Extensions (Orbit)
variable {X : Exact.Sq 27} {k : ℕ}

theorem deletion_rigidity (s : Exact.Signs X) (n : Exact.Normal X)
    (size : X.det.natAbs = 2^26*k) (big : 198087192576 ≤ k)
    (one : OneDeletion (liftQ (Exact.gram X)) ∨ OneDeletion (liftQ (Exact.gram Xᵀ))) :
    k = 198087192576 ∧
      (∃ e : Equiv.Perm (Fin 27), (Exact.gram X).submatrix e e = Order27.target) ∧
      (∃ f : Equiv.Perm (Fin 27), (Exact.gram Xᵀ).submatrix f f = Order27.target) :=
  deletion_transfer checked_walk all_certified s n size big one

theorem deletion_iff (s : Exact.Signs X) (n : Exact.Normal X)
    (size : X.det.natAbs = 2^26*k) (big : 198087192576 ≤ k) :
    OneDeletion (liftQ (Exact.gram X)) ∨ OneDeletion (liftQ (Exact.gram Xᵀ)) ↔
    k = 198087192576 ∧
      (∃ e : Equiv.Perm (Fin 27), (Exact.gram X).submatrix e e = Order27.target) ∧
      (∃ f : Equiv.Perm (Fin 27), (Exact.gram Xᵀ).submatrix f f = Order27.target) := by
  refine ⟨deletion_rigidity s n size big,?_⟩
  rintro ⟨_,⟨e,h⟩,_⟩
  have u : Orbit (liftQ (Exact.gram X)) (liftQ Order27.target) := by
    refine ⟨e,?_⟩
    rw [← h]
    rfl
  exact .inl ⟨0,(u.symm.clustered target_clustered).restrict Subtype.val_injective⟩

end Order27.Four
