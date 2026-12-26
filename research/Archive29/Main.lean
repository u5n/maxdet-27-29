import Archive29.Matrix
import Archive29.Database

/-!
# A finite set of 1,988 excluded order-29 records

Indices are zero-based in order29.txt.gz and coordinates retain their
original order.  The selection is a separate external computation.  None
of its completeness assumptions are used in these exclusions.
-/

namespace Archive29

open Matrix
open Exact (Sq Signs gram)

def archive : List (ℕ × Sq 29) := checked.map (fun c => (c.val.index,c.val.G))

def indices : List ℕ := checked.map (fun c => c.val.index)

private def increasing (x : ℕ) : List ℕ → Bool
  | [] => true
  | y::ys => decide (x < y) && increasing y ys

private theorem increasing_spec (x : ℕ) (l : List ℕ) (h : increasing x l = true) :
    (∀ z ∈ l, x < z) ∧ l.Nodup := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨e,distinct⟩ := ih y h.2
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact lt_trans h.1 (e z hz)
    · exact List.nodup_cons.mpr ⟨fun hy => lt_irrefl _ (e y hy),distinct⟩

section Metadata
set_option maxHeartbeats 500000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked_length : checked.length = 1988 := by decide +kernel

theorem archive_length : archive.length = 1988 := by
  rw [archive,List.length_map,checked_length]

theorem distinct : indices.Nodup :=
  (increasing_spec 0 indices (by decide +kernel)).2

theorem label_bounds :
    checked.all (fun c => decide (c.val.index < 1062989 ∧ 4429211904320 < c.val.root)) = true :=
  by decide +kernel

theorem method_counts :
    (checked.filter (fun c => c.val.kind = 0)).length = 5 ∧
    (checked.filter (fun c => c.val.kind = 1)).length = 1983 ∧
    (checked.filter (fun c => c.val.shift ≠ 28)).map (fun c => c.val.index) = [1062988] := by
  decide +kernel

theorem grid_total :
    (checked.map (fun c => Archive27.count c.val.shape)).sum = 99695870 := by decide +kernel

end Metadata

theorem Row.exclude_permuted (a : Row) (ok : a.ok = true) {X : Sq 29} (s : Signs X)
    (σ : Equiv.Perm (Fin 29)) : gram X ≠ a.G.submatrix σ σ := by
  intro hg
  have t : Signs (X.submatrix σ.symm id) := fun i j => s (σ.symm i) j
  apply a.exclude ok t
  have e : gram (X.submatrix σ.symm id) = (gram X).submatrix σ.symm σ.symm := by
    ext i j
    rw [gram,gram,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [e,hg]
  ext i j
  simp

theorem refuted {i : ℕ} {G : Sq 29} (h : (i,G) ∈ archive)
    {X : Sq 29} (s : Signs X) : gram X ≠ G := by
  obtain ⟨c,_,e⟩ := List.mem_map.mp h
  have hg := (Prod.mk.inj e).2
  exact fun eq => c.val.exclude c.property s (eq.trans hg.symm)

theorem refuted_permuted {i : ℕ} {G : Sq 29} (h : (i,G) ∈ archive)
    {X : Sq 29} (s : Signs X) (σ : Equiv.Perm (Fin 29)) :
    gram X ≠ G.submatrix σ σ := by
  obtain ⟨c,_,e⟩ := List.mem_map.mp h
  rw [← (Prod.mk.inj e).2]
  exact c.val.exclude_permuted c.property s σ

#print axioms checked_length
#print axioms distinct
#print axioms label_bounds
#print axioms method_counts
#print axioms grid_total
#print axioms refuted
#print axioms refuted_permuted

end Archive29
