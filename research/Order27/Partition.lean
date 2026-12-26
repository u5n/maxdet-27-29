import Order27.Clusters
import Order27.Canonical

/-! # From a clustered matrix to a genuine integer partition

Repeatedly take a largest cell. This supplies exactly the monotone
ordering expected by the finite partition checker.
-/
namespace Order27
open Matrix Exact.Blocks
variable {ι κ : Type} {G : Mat ι} {h n : ℕ}

abbrev Cell (G : Mat ι) (i : ι) := {j : ι // G i j ≠ -1}
abbrev Outside (G : Mat ι) (i : ι) := {j : ι // ¬ G i j ≠ -1}

def outside (G : Mat ι) (i : ι) : Mat (Outside G i) :=
  G.submatrix Subtype.val Subtype.val

def split (G : Mat ι) (i : ι) : Cell G i ⊕ Outside G i ≃ ι :=
  Equiv.sumCompl (fun j => G i j ≠ -1)

theorem diag_ne (r : Relax n G) (i : ι) : G i i ≠ -1 := by
  rw [r.diag]
  linarith only [Nat.cast_nonneg (α:=ℚ) n]

theorem same_cell (r : Relax n G) (c : Clustered G) {i j : ι} (mem : G i j ≠ -1)
    (k : ι) : G j k ≠ -1 ↔ G i k ≠ -1 := by
  by_cases ij : i = j
  · rw [ij]
  by_cases ki : k = i
  · subst k
    rw [mirror r.pd j i]
    exact iff_of_true mem (diag_ne r i)
  by_cases kj : k = j
  · subst k
    exact iff_of_true (diag_ne r j) mem
  have twins := c.twins i j ij ((c.values i j ij).resolve_left mem) k ki kj
  rw [mirror r.pd j k, mirror r.pd i k, twins]

theorem split_eq [DecidableEq ι] (r : Relax (4*h+3) G) (c : Clustered G) (i : ι) :
    (G + ones ι).submatrix (split G i) (split G i) =
      join (dense h (Cell G i)) (outside G i + ones (Outside G i)) := by
  ext (j|j) (k|k)
  · change G j k + ones ι j k = dense h _ j k
    rw [ones_entry, dense_entry]
    by_cases e : j = k
    · subst k
      rw [ite_eq_left rfl, r.diag]
      push_cast
      ring
    · have adj := (same_cell r c j.property k).mpr k.property
      have ne : j.val ≠ k.val := fun a => e (Subtype.ext a)
      rw [ite_eq_right e, (c.values _ _ ne).resolve_left adj]
      norm_num
  · change G j k + ones ι j k = 0
    have val : G j k = -1 := by
      by_contra ne
      exact k.property ((same_cell r c j.property k).mp ne)
    rw [ones_entry,val,neg_add_cancel]
  · change G j k + ones ι j k = 0
    have val : G k j = -1 := by
      by_contra ne
      exact j.property ((same_cell r c k.property j).mp ne)
    rw [ones_entry,mirror r.pd j k,val,neg_add_cancel]
  · rfl

variable [Fintype ι]

theorem cell_pos (r : Relax n G) (i : ι) : 0 < Fintype.card (Cell G i) :=
  Fintype.card_pos_iff.mpr ⟨⟨i,diag_ne r i⟩⟩

theorem cell_bound [Fintype κ] (G : Mat ι) {f : κ → ι} (inj : Function.Injective f) (i : κ) :
    Fintype.card (Cell (G.submatrix f f) i) ≤ Fintype.card (Cell G (f i)) := by
  apply Fintype.card_le_of_injective (fun x : Cell (G.submatrix f f) i =>
    (⟨f x, x.property⟩ : Cell G (f i)))
  intro x y eq
  exact Subtype.ext (inj (congrArg Subtype.val eq))

variable [DecidableEq ι]

theorem partition_aux (r : Relax (4*h+3) G) (c : Clustered G)
    {cap : ℕ} (many : ∀ i, Fintype.card (Cell G i) ≤ cap) :
    ∃ L, fits cap L = true ∧ L.sum = Fintype.card ι ∧
      ∃ e : Fin L.sum ≃ ι, (G + ones ι).submatrix e e = packed h L := by
  generalize size : Fintype.card ι = m
  induction m using Nat.strong_induction_on generalizing ι cap with
  | _ m ih =>
    rcases isEmpty_or_nonempty ι with emp|ne
    · have e : m = 0 := size.symm.trans (Fintype.card_eq_zero_iff.mpr emp)
      let t : Fin ([] : List ℕ).sum ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, List.sum_nil,size,e])
      exact ⟨[],rfl,e.symm,t,Matrix.ext (fun i => isEmptyElim (t i))⟩
    obtain ⟨i,_,mx⟩ := Finset.univ.exists_max_image
      (fun j => Fintype.card (Cell G j)) Finset.univ_nonempty
    have pos := cell_pos r i
    have count := Fintype.card_congr (split G i)
    rw [Fintype.card_sum,size] at count
    have cap' (k : Outside G i) : Fintype.card (Cell (outside G i) k) ≤
        Fintype.card (Cell G i) :=
      (cell_bound G Subtype.val_injective k).trans (mx k (Finset.mem_univ _))
    obtain ⟨L,valid,total,e,eq⟩ := ih (Fintype.card (Outside G i)) (by omega)
      (r.restrict Subtype.val_injective) (c.restrict Subtype.val_injective) cap' rfl
    refine ⟨Fintype.card (Cell G i) :: L, ?_, ?_, ?_⟩
    · simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨pos,many i⟩,valid⟩
    · rw [List.sum_cons,total,count]
    · change (outside G i + ones (Outside G i)).submatrix e e = _ at eq
      obtain ⟨f,hf⟩ := pack_step (ι:=Cell G i) e eq
      rw [← split_eq r c i] at hf
      refine ⟨f.trans (split G i), ?_⟩
      rw [submatrix_submatrix] at hf
      exact hf

/-- A simultaneous row and column permutation of the clustered matrix
gives the canonical model, and its determinant has the displayed value. -/
theorem clustered_model (hh : 0 < h) (r : Relax (4*h+3) G) (c : Clustered G)
    (small : Fintype.card ι ≤ 4*h+3) :
    ∃ L, fits (Fintype.card ι) L = true ∧ L.sum = Fintype.card ι ∧
      (∃ e : Fin L.sum ≃ ι, G.submatrix e e = model h L) ∧
      4 * G.det = (4:ℚ)^Fintype.card ι * value h L := by
  obtain ⟨L,valid,total,e,eq⟩ := partition_aux r c
    (fun i => Fintype.card_subtype_le (fun j => G i j ≠ -1))
  have shift : G.submatrix e e = model h L := by
    rw [model, ← eq]
    ext i j
    simp only [submatrix_apply,Matrix.add_apply,Matrix.sub_apply,ones_entry,add_sub_cancel_right]
  refine ⟨L,valid,total,⟨e,shift⟩,?_⟩
  have bound := (realization hh valid (total.trans_le small)).2
  rw [← shift,det_submatrix_equiv_self,total] at bound
  exact bound

end Order27
