import Global27.Place

/-! # The colour sort and ordered set are lossless

All subsequent steps are independent of the quality of the colour
refinement. The order only needs to be a permutation.
-/
namespace Global27
open Matrix Exact

variable {r : ℕ} {g : Block} {G : Sq 27} {s : Set27} {f : Fin r → I}


theorem place_perm {α : Type} (cmp : α → α → Bool) (x : α) (xs : List α) :
    (placeBy cmp x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [placeBy]
    split
    · exact List.Perm.refl _
    exact (ih.cons y).trans (List.Perm.swap _ _ _)

theorem ordered_perm {α : Type} (xs : List α) (cmp : α → α → Bool) :
    (ordered xs cmp).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (place_perm cmp x _).trans (ih.cons _)

theorem permutation (g : Block) (r : ℕ) : (order g r).Perm (List.range r) := by
  unfold order
  dsimp only
  refine (List.Perm.map Prod.snd (ordered_perm _ _)).trans ?_
  simp [List.map_map,Function.comp_def]

theorem reordered {o : List ℕ} (h : o.Perm (List.range r)) (g : Block) :
    ∃ p : Equiv.Perm (Fin r), (mat g r).submatrix p p = mat (permute g r o) r := by
  have len : o.length = r := h.length_eq.trans List.length_range
  have nd := h.nodup_iff.mpr List.nodup_range
  let key (i : Fin r) := (o[i.val]?).getD 0
  have rep (i : Fin r) : key i = o.get (Fin.cast len.symm i) := by
    rw [show key i = (o[i.val]?).getD 0 from rfl,
      List.getElem?_eq_getElem (by omega : i.val < o.length)]
    rfl
  have small (i : Fin r) : key i < r := by
    rw [rep]
    exact List.mem_range.mp (h.mem_iff.mp (List.get_mem _ _))
  let p (i : Fin r) : Fin r := ⟨key i,small i⟩
  have inj : Function.Injective p := by
    intro i j eq
    have eq' : key i = key j := congrArg Fin.val eq
    rw [rep,rep,nd.get_inj_iff] at eq'
    exact Fin.ext (congrArg (@Fin.val o.length) eq')
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),?_⟩
  ext i j
  exact (cell_block (fun a b => cell g (o[a]?.getD 0) (o[b]?.getD 0)) i.isLt j.isLt).symm

theorem Place.tidy (h : Place G s (mat g r) f) :
    ∃ w, Place G s (mat (Global27.tidy g r) r) w := by
  obtain ⟨p,e⟩ := reordered (permutation g r) g
  exact ⟨_,h.rename p (fun i j => congrArg (fun A : Sq r => A i j) e)⟩

theorem mem_distinct {xs : List Block} : g ∈ distinct xs ↔ g ∈ xs := by
  rw [distinct,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem]

end Global27
