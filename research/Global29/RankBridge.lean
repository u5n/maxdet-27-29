import Global29.RankLower

/-!
# Linking the rank checker to arbitrary principal placements

Repeated columns cover the restricted row space. A rank lower bound,
independent of those repetitions, is certified by the separating
functionals. The orientation assumption already includes every width.
-/
namespace Global29
open Exact Matrix Overlap Upper29

variable {r : ℕ} {g : Raw} {X : Sq 29} {R U : FSet} {w : Fin r → I}
    {m : Mark}

theorem actual_anchor (place : Place (gram X) R (g.mat r) w)
    (sub : U ⊆ R) (a : Fin r) (z : g.col a=[]) :
    Anchor (defect X) U := by
  refine ⟨w a,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := (place.range i).mp (sub hi)
  rw [defect_eq,exposed place,z]
  simp [value,applySparse]

noncomputable def exposedRow (R : FSet) (w : Fin r → I) (v : Sparse) (j : I) : ℚ :=
  if j ∈ R then
    1+4*(value v (Function.extend w Fin.val 0 j):ℚ)
  else 0

theorem row_value (place : Place (gram X) R (g.mat r) w)
    (i : Fin r) (hi : w i ∈ U) :
    (mask U*defect X*mask R).row (w i) = exposedRow R w (g.col i) := by
  have sym : (defect X)ᵀ=defect X := by simp [defect,delta]
  funext j
  rw [Matrix.row_apply,mul_mask,mask_mul,ite_eq_left hi,exposedRow]
  by_cases hj : j ∈ R
  · obtain ⟨k,rfl⟩ := (place.range _).mp hj
    have e : defect X (w i) (w k) = defect X (w k) (w i) :=
      congrArg (fun M : Mat => M (w k) (w i)) sym
    rw [e,defect_eq,exposed place,place.inj.extend_apply]
  rw [ite_eq_right hj,ite_eq_right hj]

theorem row_span (place : Place (gram X) R (g.mat r) w)
    (M : Finset Sparse)
    (mem : ∀ i ∈ U, ∃ k : Fin r, w k=i ∧ g.col k ∈ M) :
    height (defect X) U R ≤ M.card := by
  classical
  let Y := M.image (exposedRow R w)
  let D := mask U*defect X*mask R
  have sub : Submodule.span ℚ (Set.range D.row) ≤ Submodule.span ℚ (Y:Set (I → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ U
    · obtain ⟨k,rfl,v⟩ := mem i hi
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨g.col k,v,(row_value place k hi).symm⟩
    have z : D.row i=0 := by
      funext j
      simp [D,mul_mask,mask_mul,hi]
    rw [z]
    exact Submodule.zero_mem _
  rw [height,Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono sub).trans ?_
  have upper : Module.finrank ℚ (Submodule.span ℚ (Y:Set (I → ℚ))) ≤ Y.card := by
    simpa using (finrank_span_le_card (R:=ℚ) (Y:Set (I → ℚ)))
  exact upper.trans Finset.card_image_le

theorem marked_rows (place : Place (gram X) R (g.mat r) w) (m : Mark) :
    ∃ U ⊆ R, U.card=(m.group r).length ∧
      height (defect X) U R ≤ ((m.group r).map g.col).eraseDups.length := by
  let s := (m.group r).toFinset
  let f (i : ℕ) := if h : i < r then w ⟨i,h⟩ else (0:I)
  have small (i) (h : i ∈ s) : i < r :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  have inj : Set.InjOn f (s:Set ℕ) := by
    intro i hi j hj eq
    rw [show f i = _ from dite_eq_left (small _ hi),
      show f j = _ from dite_eq_left (small _ hj)] at eq
    exact congrArg Fin.val (place.inj eq)
  refine ⟨s.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rw [show f k = _ from dite_eq_left (small _ hk)]
    exact place.mem _
  · rw [Finset.card_image_of_injOn inj]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  refine le_trans (row_span place _ ?_) (List.toFinset_card_le _)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨⟨k,small _ hk⟩,by simp [f,small k hk],?_⟩
  exact List.mem_toFinset.mpr (List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨k,List.mem_toFinset.mp hk,rfl⟩))

theorem Mark.impossible (ok : m.check g r = true)
    (fit : Fits X) (place : Place (gram X) R (g.mat r) w) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨point,lo,hi,scoreBound⟩,zero⟩,works⟩ := ok
  have lower := (TrialRows.read point zero works).lower place
  obtain ⟨U,sub,size,upper⟩ := marked_rows place m
  have anch := actual_anchor place sub ⟨m.point,point⟩ zero
  have le := fit.strict sub anch (by rwa [size]) (by rwa [size])
  rw [score,size] at le
  unfold grade at scoreBound
  omega

#check Mark.impossible
#print axioms Mark.impossible
end Global29
