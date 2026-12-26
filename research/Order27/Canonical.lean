import Order27.Relaxation
import Order27.BlockData

/-! # Canonical matrices attached to partitions

The order of the blocks is the order of the list. The realization and
the determinant computation are uniform in h and all valid partitions.
-/
namespace Order27
open Matrix Exact.Blocks

def divide (r : ℕ) (L : List ℕ) : Fin (r::L).sum ≃ Fin r ⊕ Fin L.sum :=
  (finCongr List.sum_cons).trans finSumFinEquiv.symm

def packed (h : ℕ) : (L : List ℕ) → Mat (Fin L.sum)
  | [] => 1
  | r::L =>
    (join (dense h (Fin r)) (packed h L)).submatrix (divide r L) (divide r L)

/-- The canonical matrix 4h I + 4 diag(J_r) - J. -/
def model (h : ℕ) (L : List ℕ) := packed h L - ones (Fin L.sum)

variable {h cap : ℕ} {L : List ℕ}

local instance : IsEmpty (Fin ([] : List ℕ).sum) := by rw [List.sum_nil]; infer_instance

theorem packed_stats (hh : 0 < h) (valid : fits cap L = true) :
    Stats (packed h L) (prodPart h L) (partSum h L) := by
  induction L generalizing cap with
  | nil => exact Stats.empty _
  | cons r L ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at valid
    have base : Stats (dense h (Fin r)) (factor h r) (mass h r) := by
      have st := Stats.dense_block hh (show 0 < Fintype.card (Fin r) by
        rw [Fintype.card_fin]; exact valid.1.1)
      rwa [Fintype.card_fin] at st
    exact (base.joined (ih valid.2)).relabel (divide r L)

theorem packed_entries (h : ℕ) (L : List ℕ) :
    (∀ i, packed h L i i = 4*h+4) ∧
    ∀ i j, i ≠ j → packed h L i j = 0 ∨ packed h L i j = 4 := by
  induction L with
  | nil => exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | cons r L ih =>
    let M := join (dense h (Fin r)) (packed h L)
    have diag (k) : M k k = 4*h+4 := by
      rcases k with k|k
      · change dense h _ k k = _
        rw [dense_entry,ite_eq_left rfl]
      · exact ih.1 k
    have edge (k l) (ne : k ≠ l) : M k l = 0 ∨ M k l = 4 := by
      rcases k with k|k <;> rcases l with l|l
      · right
        change dense h _ k l = _
        rw [dense_entry,ite_eq_right (fun e => ne (congrArg Sum.inl e))]
      · exact .inl rfl
      · exact .inl rfl
      · exact ih.2 _ _ (fun e => ne (congrArg Sum.inr e))
    exact ⟨fun i => diag (divide r L i),
      fun i j ij => edge (divide r L i) (divide r L j) ((divide r L).injective.ne ij)⟩

theorem realization (hh : 0 < h) (valid : fits cap L = true) (small : L.sum ≤ 4*h+3) :
    Relax (4*h+3) (model h L) ∧ 4 * (model h L).det = (4:ℚ)^L.sum * value h L := by
  obtain ⟨pd,det⟩ := (packed_stats hh valid).unshift (prod_pos hh L) (partSum_lt hh valid small)
  rw [Fintype.card_fin] at det
  obtain ⟨diag,off⟩ := packed_entries h L
  refine ⟨⟨pd, ?_, ?_⟩,det⟩
  · intro i
    rw [model,Matrix.sub_apply,diag,ones_entry]
    push_cast
    ring
  · intro i j ne
    rw [model,Matrix.sub_apply,ones_entry]
    rcases off i j ne with e|e
    · rw [e,zero_sub]
      exact minus_one
    · rw [e,show (4:ℚ)-1 = 3 by norm_num]
      exact three

theorem dense_reindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (h : ℕ) : (dense h κ).submatrix e e = dense h ι := by
  ext i j
  simp only [submatrix_apply,dense_entry,e.injective.eq_iff]

theorem pack_step {ι κ : Type} [Fintype ι] [DecidableEq ι] {A : Mat κ}
    (e : Fin L.sum ≃ κ) (he : A.submatrix e e = packed h L) :
    ∃ f : Fin (Fintype.card ι :: L).sum ≃ ι ⊕ κ,
      (join (dense h ι) A).submatrix f f = packed h (Fintype.card ι :: L) := by
  let x := (Fintype.equivFin ι).symm
  let y := Equiv.sumCongr x e
  refine ⟨(divide _ L).trans y, ?_⟩
  have rel : (join (dense h ι) A).submatrix y y = join (dense h (Fin (Fintype.card ι)))
      (packed h L) := by
    change (fromBlocks (dense h ι) 0 0 A).submatrix (Sum.map x e) (Sum.map x e) = _
    rw [fromBlocks_submatrix_sumMap, dense_reindex, he]
    rfl
  rw [packed,← rel,submatrix_submatrix]
  rfl

end Order27
