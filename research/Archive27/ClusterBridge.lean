import Archive27.Opposite
import Order27.ClusteredOptimum

/-!
# Only one clustered side is needed

The rational obstruction of Order27 identifies a clustered side at or above
the record. The signed contrasts then force the other side. Here the two
block orders are related explicitly by reversal.
-/

namespace Archive27

open Matrix
open Exact (Sq gram Signs Normal)

private theorem reversal : Order27.target = winner.submatrix Fin.revPerm Fin.revPerm := by
  have h : ∀ z : Fin 27 × Fin 27, Order27.target z.1 z.2 =
      winner (Fin.revPerm z.1) (Fin.revPerm z.2) := by decide +kernel
  exact Matrix.ext (fun i j => h (i,j))

theorem standard_iff {G : Sq 27} :
    Standard G ↔ ∃ σ : Equiv.Perm (Fin 27), G.submatrix σ σ = Order27.target := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨Fin.revPerm.trans e.symm,?_⟩
    rw [he,reversal]
    ext i j
    simp
  · rintro ⟨e,he⟩
    refine ⟨e.symm.trans Fin.revPerm,?_⟩
    rw [reversal] at he
    have q := congrArg (fun M : Sq 27 => M.submatrix e.symm e.symm) he
    ext i j
    have p := congrArg (fun M : Sq 27 => M i j) q
    simpa using p

theorem clustered_one_side {X : Sq 27} {k : ℕ}
    (s : Signs X) (n : Normal X) (size : X.det.natAbs = 2^26*k)
    (hk : 198087192576 ≤ k) (cl : Order27.Clustered (Order27.liftQ (gram X))) :
    k = 198087192576 ∧ Standard (gram X) ∧ Standard (gram Xᵀ) := by
  have nz : X.det ≠ 0 := by intro z;rw [z] at size;omega
  have c := Exact.candidate s n nz
  rw [size] at c
  obtain ⟨eq,e⟩ := Order27.clustered_rigidity c hk cl
  have a := standard_iff.mpr e
  exact ⟨eq,a,opposite_standard s n.2 a⟩

theorem clustered_either_side {X : Sq 27} {k : ℕ}
    (s : Signs X) (n : Normal X) (size : X.det.natAbs = 2^26*k)
    (hk : 198087192576 ≤ k)
    (cl : Order27.Clustered (Order27.liftQ (gram X)) ∨
      Order27.Clustered (Order27.liftQ (gram Xᵀ))) :
    k = 198087192576 ∧
    (∃ e : Equiv.Perm (Fin 27), (gram X).submatrix e e = Order27.target) ∧
    (∃ f : Equiv.Perm (Fin 27), (gram Xᵀ).submatrix f f = Order27.target) := by
  rw [← standard_iff,← standard_iff]
  rcases cl with l|r
  · exact clustered_one_side s n size hk l
  · obtain ⟨eq,a,b⟩ := clustered_one_side (Exact.trans_sign s)
      (Exact.trans_normal n) (by rwa [Matrix.det_transpose]) hk r
    rw [Matrix.transpose_transpose] at b
    exact ⟨eq,b,a⟩

#print axioms clustered_either_side

end Archive27
