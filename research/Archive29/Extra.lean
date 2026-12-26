import Archive29.Main
import Archive29.ExtraData

/-!
# Six more order-29 exclusions

The four real separators are rounded to exact integers.  Their constant
terms are absorbed into the square of a singleton class sum.  The other
two rows are handled by the main modulo-31 test.
-/

namespace Archive29

open Matrix
open Exact (Sq Signs gram)
open Archive27 (ZM Box Point signedSum energy polynomial keep count below each each_iff
  below_lane lane keep_lane place place_lt)

namespace Row

def retained (a : Row) (j : ℕ) :=
  keep a.w (count a.tile) a.r (a.Q j) (polynomial a.w a.tile (a.origin j) 32768 a.D 0)

def inequalityOK (a : Row) : Bool :=
  a.basic && decide (25 ≤ a.w) && decide (a.target < 0) &&
    decide (a.descriptor.magnitude ≤ 16384) &&
    each (fun j => below a.w (count a.tile) (a.retained j) 14) a.tiles

theorem inequality_excludes (a : Row) (ok : a.inequalityOK = true)
    {X : Sq 29} (s : Signs X) : gram X ≠ a.G := by
  intro hg
  simp only [inequalityOK,Bool.and_eq_true,decide_eq_true_eq,each_iff] at ok
  obtain ⟨⟨⟨⟨hb,wide⟩,neg⟩,bound⟩,masks⟩ := ok
  have h := structural hb
  have spare := h.spare
  have hwp : 32768 * 1024 ≤ 2^a.w :=
    le_trans (show 32768 * 1024 ≤ 2^25 by decide) (Nat.pow_le_pow_right (by decide) wide)
  apply (not_lt_of_ge _ neg)
  rw [← h.target_id hg]
  apply Finset.sum_nonneg
  intro k _
  let v : Fin a.m → ℤ := fun i => a.P X i k
  have hp : a.descriptor.Profile v := h.profile s k
  have hc : energy a.C v = a.goal := h.column_energy s hg k
  obtain ⟨x,hx,ex⟩ := hp.reflect
  obtain ⟨j,y,hy,ey⟩ := find_tile (a := a) hx
  have hv (A : ZM) : energy A (signedSum (a.origin j) y) = energy A v :=
    (ey A).trans (ex A)
  have hz := h.Q_zero hy ((hv a.C).trans hc)
  have eq := (polynomial_lane29 (by omega) h.small hy (by decide) hwp (a.origin j) a.D 0).eq
  rw [sub_zero,hv,← Int.natCast_emod] at eq
  have small : lane a.w (a.retained j) (place a.tile y) % 32768 < 16384 :=
    below_lane (show 14 < a.w by omega) (place_lt hy) (masks j)
  unfold retained at small
  rw [keep_lane (by omega) (place_lt hy) hz] at small
  have b : -16384 ≤ energy a.D v := (abs_le.mp (le_trans hp.bound bound)).1
  change 0 ≤ energy a.D v
  omega

end Row

section Checks
set_option maxHeartbeats 500000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem four_checked : four.all Row.inequalityOK = true := by decide +kernel
theorem two_checked : two.all Row.ok = true := by decide +kernel

theorem four_targets : four.map Row.target = [-748,-18,-644,-58] := by decide +kernel

theorem extra_labels :
    (four ++ two).map Row.index = [856494,865387,864752,866461,808841,858226] := by
  decide +kernel

def combined : List (ℕ × Sq 29) :=
  archive ++ (four ++ two).map (fun a => (a.index,a.G))

theorem combined_length : combined.length = 1994 := by
  rw [combined,List.length_append,archive_length,List.length_map]
  decide +kernel

theorem combined_distinct : (combined.map Prod.fst).Nodup := by
  have e : archive.map Prod.fst = indices := by
    simp only [indices,archive,List.map_map,Function.comp_def]
  have f : ((four ++ two).map (fun a => (a.index,a.G))).map Prod.fst =
      (four ++ two).map Row.index := by
    simp only [List.map_map,Function.comp_def]
  rw [combined,List.map_append,e,f,List.nodup_append]
  refine ⟨distinct,by decide +kernel,?_⟩
  have disjoint :
      indices.all (fun i => ((four ++ two).map Row.index).all (fun j => i != j)) = true :=
    by decide +kernel
  simpa only [List.all_eq_true,bne_iff_ne] using disjoint

end Checks

theorem combined_refuted {i : ℕ} {G : Sq 29} (h : (i,G) ∈ combined)
    {X : Sq 29} (s : Signs X) : gram X ≠ G := by
  rcases List.mem_append.mp h with h|h
  · exact refuted h s
  obtain ⟨a,ha,e⟩ := List.mem_map.mp h
  rw [← (Prod.mk.inj e).2]
  rcases List.mem_append.mp ha with h|h
  · exact a.inequality_excludes (List.all_eq_true.mp four_checked a h) s
  · exact a.exclude (List.all_eq_true.mp two_checked a h) s

theorem combined_refuted_permuted {i : ℕ} {G : Sq 29} (h : (i,G) ∈ combined)
    {X : Sq 29} (s : Signs X) (σ : Equiv.Perm (Fin 29)) :
    gram X ≠ G.submatrix σ σ := by
  intro hg
  have t : Signs (X.submatrix σ.symm id) := fun i j => s (σ.symm i) j
  apply combined_refuted h t
  have e : gram (X.submatrix σ.symm id) = (gram X).submatrix σ.symm σ.symm := by
    ext i j
    rw [gram,gram,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [e,hg]
  ext i j
  simp

#print axioms four_targets
#print axioms extra_labels
#print axioms combined_length
#print axioms combined_distinct
#print axioms combined_refuted
#print axioms combined_refuted_permuted

end Archive29
