import Order27.BlockInvariant
import Mathlib.Data.Fin.Rev

/-! # Exact obstruction and equality case on the clustered locus

The six non-record square partitions all have residue two at three.
Thus the local test rules them out even for rational Gram matrices.
The remaining matrix is exhibited with the paper's first block of size six.
-/
namespace Order27
open Matrix Exact.Blocks Three

def localTable (L : List ℕ) : Bool :=
  fits 27 L && decide (L.sum = 27) &&
    decide (blockMark 6 L = if L = tamura then 0 else 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem local_table : squareParts.all localTable = true := by decide +kernel

theorem only_tamura {L : List ℕ} (mem : L ∈ squareParts) (p : RationalGram (model 6 L)) :
    L = tamura := by
  have test := List.all_eq_true.mp local_table L mem
  simp only [localTable,Bool.and_eq_true,decide_eq_true_eq] at test
  have z := block_obstruction (by decide : 0 < 6) test.1.1 test.1.2.le p
  by_contra ne
  rw [test.2,ite_eq_right ne] at z
  exact (by decide : (2 : Fin 4) ≠ 0) z

/-- The normalized Gram in the order used for the published witness. -/
def target : Exact.Sq 27 := Matrix.of (fun i j =>
  if i = j then 27 else if (i.val+1)/7 = (j.val+1)/7 then 3 else -1)

def orient : Fin 27 ≃ Fin tamura.sum := Fin.revPerm.trans (finCongr (by decide))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem target_eq :
    (model 6 tamura).submatrix orient orient = liftQ target := by
  have check : ∀ p : Fin 27 × Fin 27,
      model 6 tamura (orient p.1) (orient p.2) = liftQ target p.1 p.2 := by decide +kernel
  exact Matrix.ext (fun i j => check (i,j))

variable {A : Exact.Sq 27} {k : ℕ}

/-- Every clustered candidate at least as good as Tamura's has the same
value and Gram matrix up to simultaneous row and column permutation. -/
theorem clustered_rigidity (c : Exact.Candidate A (2^26*k)) (hk : 198087192576 ≤ k)
    (cl : Clustered (liftQ A)) :
    k = 198087192576 ∧ ∃ e : Equiv.Perm (Fin 27), A.submatrix e e = target := by
  obtain ⟨L,mem,sq,fac,e,eq⟩ := clustered_cases c hk cl
  have id := only_tamura mem fac
  subst L
  have val : value 6 tamura = 198087192576^2 := by decide +kernel
  have square := sq.symm.trans val
  have size := congrArg Nat.sqrt square
  rw [Nat.sqrt_eq',Nat.sqrt_eq'] at size
  let q : Equiv.Perm (Fin 27) := orient.trans e
  refine ⟨size,q,?_⟩
  have perm := target_eq
  rw [← eq,submatrix_submatrix] at perm
  apply Matrix.ext
  intro i j
  apply Int.cast_injective (α:=ℚ)
  exact congrArg (fun M : Mat (Fin 27) => M i j) perm

theorem clustered_upper (c : Exact.Candidate A (2^26*k)) (cl : Clustered (liftQ A)) :
    k ≤ 198087192576 := by
  by_contra! big
  exact big.ne (clustered_rigidity c big.le cl).1.symm

/-- This is a restricted two-sided result. Clustering is an explicit
hypothesis, not a conclusion about all maximizers. -/
theorem clustered_sides {X : Exact.Sq 27} (s : Exact.Signs X) (n : Exact.Normal X)
    (size : X.det.natAbs = 2^26*k) (hk : 198087192576 ≤ k)
    (left : Clustered (liftQ (Exact.gram X)))
    (right : Clustered (liftQ (Exact.gram Xᵀ))) :
    k = 198087192576 ∧
    (∃ e : Equiv.Perm (Fin 27), (Exact.gram X).submatrix e e = target) ∧
    (∃ f : Equiv.Perm (Fin 27), (Exact.gram Xᵀ).submatrix f f = target) := by
  have nz : X.det ≠ 0 := by intro bad; rw [bad] at size;omega
  have l := Exact.candidate s n nz
  have r := Exact.candidate (Exact.trans_sign s) (Exact.trans_normal n) (by rwa [det_transpose])
  rw [size] at l
  rw [det_transpose,size] at r
  obtain ⟨eq,a⟩ := clustered_rigidity l hk left
  exact ⟨eq,a,(clustered_rigidity r hk right).2⟩

end Order27
