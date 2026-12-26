import Global29.BranchCount
import Global29.BranchGrowth

/-!
# A sound one-word rank filter after the 27-point scan
-/
namespace Global29
open Exact Matrix Overlap Upper29 Upper29.Cover Upper29.Cover.Ends Upper29.Cover.Sprint

variable {g : Raw} {X : Sq 29} {R : FSet} {j : I}
    {w : Fin 27 → I} {b : Input} {m : Fence} {a : Branch}

namespace Fence

private theorem row_after (new : j ∉ R)
    (place : Place (gram X) R (g.mat 27) w)
    (x : Upper29.row (gram X) w j = values b 27) {i : Fin 27} (flat : b i=0)
    {U : FSet} (hi : w i ∈ U) :
    (Overlap.mask U*defect X*Overlap.mask (insert j R)).row (w i) =
      fun k => if k=j then 1 else exposedRow R w (g.col i) k := by
  funext k
  by_cases e : k=j
  · subst k
    rw [Matrix.row_apply,mul_mask,mask_mul,ite_eq_left (Finset.mem_insert_self _ _),
      ite_eq_left hi,incident place new x,flat]
    norm_num
  rw [ite_eq_right e,← congrFun (row_value place i hi) k]
  simp only [Matrix.row_apply,mul_mask,Finset.mem_insert,e,false_or]

private theorem rank_after (new : j ∉ R)
    (place : Place (gram X) R (g.mat 27) w)
    (x : Upper29.row (gram X) w j = values b 27)
    {U : FSet} (mem : ∀ i ∈ U, ∃ t : Fin 27, w t=i ∧ t.val ∈ m.chosen b) :
    height (defect X) U (insert j R) ≤ ((m.items.map g.col).eraseDups).length := by
  classical
  let L := (m.items.map g.col).eraseDups
  let Y := L.toFinset.image fun s => (fun k => if k=j then (1:ℚ) else exposedRow R w s k)
  let D := Overlap.mask U * defect X * Overlap.mask (insert j R)
  have sub : Submodule.span ℚ (Set.range D.row) ≤ Submodule.span ℚ (Y:Set (I → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ U
    · obtain ⟨t,rfl,h⟩ := mem i hi
      have ht := chosen_mem.mp h
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨g.col t,List.mem_toFinset.mpr (List.mem_eraseDups.mpr
        (List.mem_map.mpr ⟨_,ht.1,rfl⟩)),(row_after new place x ht.2 hi).symm⟩
    have z : D.row i=0 := by
      funext k
      simp [D,mul_mask,mask_mul,hi]
    rw [z]
    exact Submodule.zero_mem _
  rw [height,Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono sub).trans ?_
  have upper : Module.finrank ℚ (Submodule.span ℚ (Y:Set (I → ℚ))) ≤ Y.card := by
    simpa using finrank_span_le_card (R:=ℚ) (Y:Set (I → ℚ))
  exact upper.trans (Finset.card_image_le.trans (List.toFinset_card_le _))

private theorem safe {k : ℕ} (ok : m.check g k = true) (fit : Fits X) (new : j ∉ R)
    (place : Place (gram X) R (g.mat 27) w)
    (h : Page.Cap g b 27) (x : Upper29.row (gram X) w j = values b 27)
    (pt : Fin 27) (anchor : g.col pt=[])
    (low : k+3 ≤ height (defect X) (insert j R) (insert j R)) :
    m.permit (tag b 27) = true := by
  rw [permit,counted ok h,decide_eq_true_eq]
  by_contra! bad
  have check := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)
  obtain ⟨pos,_,top,scoreB⟩ := check
  let f (i : ℕ) := if hi : i<27 then w ⟨i,hi⟩ else (0:I)
  have small (i) (hi : i ∈ m.chosen b) : i<27 := items_lt (chosen_mem.mp hi).1
  have inj : Set.InjOn f (m.chosen b:Set ℕ) := by
    intro i hi l hl e
    rw [show f i = _ from dite_eq_left (small i hi),
      show f l = _ from dite_eq_left (small l hl)] at e
    exact congrArg Fin.val (place.inj e)
  let U := (m.chosen b).image f
  have mem (i) (hi : i ∈ U) : ∃ t : Fin 27, w t=i ∧ t.val ∈ m.chosen b := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨⟨t,small _ ht⟩,by simp [f,small t ht],ht⟩
  have sub : U ⊆ R := by
    intro i hi
    obtain ⟨t,rfl,_⟩ := mem i hi
    exact place.mem _
  have size : U.card = (m.chosen b).card := Finset.card_image_of_injOn inj
  have inc : m.chosen b ⊆ m.items.toFinset :=
    fun _ hi => List.mem_toFinset.mpr (chosen_mem.mp hi).1
  have n := (Finset.card_le_card inc).trans (List.toFinset_card_le _)
  have upper := rank_after new place x mem
  have anch := actual_anchor place sub pt anchor
  have scoreA := fit.strict (sub.trans (Finset.subset_insert j R)) anch (by omega) (by omega)
  unfold score at scoreA
  unfold Mark.grade at scoreB
  have smooth : ((U.card:ℤ)^2-(m.least:ℤ)^2) ≤ 56*((U.card:ℤ)-m.least) := by
    nlinarith only [mul_nonneg (by omega : 0 ≤ (U.card:ℤ)-m.least)
      (by omega : 0 ≤ 56-(U.card:ℤ)-m.least)]
  omega

end Fence

theorem Branch.safe (ok : a.check g = true) (fit : Fits X) (new : j ∉ R)
    (place : Place (gram X) R (g.mat 27) w)
    (h : Page.Cap g b 27) (x : Upper29.row (gram X) w j = values b 27) :
    a.allow (tag b 27) = true := by
  rw [allow,Bool.or_eq_true]
  by_cases done : (a.fences.isEmpty || a.flat (tag b 27)) = true
  · exact Or.inl done
  right
  rw [Bool.or_eq_true,not_or] at done
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,every_iff,decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pt,zero⟩,rank⟩,balanced⟩,kill⟩,fences⟩ := ok.resolve_left done.1
  have lower := gain rank pt zero balanced kill new place h x done.2
  exact List.all_eq_true.mpr fun u hu =>
    Fence.safe (List.all_eq_true.mp fences u hu) fit new place h x ⟨_,pt⟩ zero lower

#check Branch.safe
#print axioms Branch.safe
end Global29
