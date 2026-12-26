import Order27.ExtensionData
import Order27.Energy

/-! # From an ordinary column to block counts

We use no symmetry reduction in the search. At the matrix level two
ordinary columns are equivalent whenever each individual block has
the same number of entries equal to three in the two columns.
-/
namespace Order27.Extensions
open Matrix
variable {ι : Type} {r : ℕ} {L : List ℕ}

def Ordinary (x : ι → ℚ) := ∀ i, x i = -1 ∨ x i = 3

theorem Ordinary.comp {κ : Type} {x : ι → ℚ} (h : Ordinary x) (f : κ → ι) :
    Ordinary (x ∘ f) := fun i => h (f i)

def count (x : Fin r → ℚ) := Fintype.card {i // x i = 3}

theorem count_le (x : Fin r → ℚ) : count x ≤ r :=
  (Fintype.card_subtype_le (fun i => x i = 3)).trans_eq (Fintype.card_fin r)

theorem count_empty {x : Fin r → ℚ} (h : Ordinary x) (e : count x = 0) (i : Fin r) :
    x i = -1 := by
  apply (h i).resolve_right
  intro hi
  exact (Fintype.card_pos_iff.mpr ⟨(⟨i,hi⟩ : {j // x j = 3})⟩).ne' e

theorem count_full {x : Fin r → ℚ} (e : count x = r) (i : Fin r) :
    x i = 3 := by
  by_contra ne
  exact ((Fintype.card_subtype_lt (p:=fun j => x j = 3) (x:=i) ne).trans_eq (Fintype.card_fin r)).ne e

theorem sum_column {x : Fin r → ℚ} (h : Ordinary x) (f : ℚ → ℚ) :
    ∑ i, f (x i) = (count x:ℚ) * f 3 + ((r:ℚ) - count x) * f (-1) := by
  let p := fun i => x i = 3
  rw [← Equiv.sum_comp (Equiv.sumCompl p) (fun i => f (x i)), Fintype.sum_sum_type]
  have yes (i : {i // p i}) : f (x (Equiv.sumCompl p (.inl i))) = f 3 :=
    congrArg f i.property
  have no (i : {i // ¬p i}) : f (x (Equiv.sumCompl p (.inr i))) = f (-1) :=
    congrArg f ((h i).resolve_right i.property)
  simp only [yes,no,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_subtype_compl,Fintype.card_fin]
  change (count x:ℚ) * _ + ↑(r - count x) * _ = _
  rw [Nat.cast_sub (count_le x)]

theorem block_equiv {x y : Fin r → ℚ} (hx : Ordinary x) (hy : Ordinary y)
    (e : count x = count y) : ∃ σ : Equiv.Perm (Fin r), x ∘ σ = y := by
  let p := fun i => x i = 3
  let q := fun i => y i = 3
  let a : {i // q i} ≃ {i // p i} := Fintype.equivOfCardEq e.symm
  let b : {i // ¬q i} ≃ {i // ¬p i} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl q p e.symm)
  refine ⟨(Equiv.sumCompl q).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl p)),?_⟩
  funext i
  obtain ⟨i,rfl⟩ := (Equiv.sumCompl q).surjective i
  simp only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases i with i|i
  · exact (a i).property.trans i.property.symm
  · exact ((hx (b i)).resolve_right (b i).property).trans
      ((hy i).resolve_right i.property).symm

def head (r : ℕ) (L : List ℕ) (x : Fin (r::L).sum → ℚ) : Fin r → ℚ :=
  (x ∘ (divide r L).symm) ∘ Sum.inl

def tail (r : ℕ) (L : List ℕ) (x : Fin (r::L).sum → ℚ) : Fin L.sum → ℚ :=
  (x ∘ (divide r L).symm) ∘ Sum.inr

theorem Ordinary.head {x : Fin (r::L).sum → ℚ} (h : Ordinary x) :
    Ordinary (head r L x) := (h.comp _).comp _

theorem Ordinary.tail {x : Fin (r::L).sum → ℚ} (h : Ordinary x) :
    Ordinary (tail r L x) := (h.comp _).comp _

def digits : (L : List ℕ) → (Fin L.sum → ℚ) → List ℕ
  | [], _ => []
  | r::L, x => count (head r L x) :: digits L (tail r L x)

theorem digits_valid (L : List ℕ) (x : Fin L.sum → ℚ) : Counts L (digits L x) := by
  induction L with
  | nil => exact .nil
  | cons r L ih => exact .cons (count_le _) (ih _)

end Order27.Extensions
