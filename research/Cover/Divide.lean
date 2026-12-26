import Global29.RankBridge
import Cover.Pass

/-!
# Splitting a class of equal shifted rows costs two ranks

A class is taken on the old square only. A new column distinguishing
two members increases the rectangular rank, then symmetry forces the
new square to gain at least two ranks. This proof does not use any
nondegeneracy of the old square.
-/
namespace Upper29.Cover.Ends
open Exact Matrix Overlap Global29

variable {B : Mat} {R S U : FSet} {a b j : I} {g : Raw} {X : Sq 29}
    {w : Fin 27 → I} {v : Input}

theorem rise (sym : Bᵀ=B) (inc : R ⊆ S) (ha : a ∈ R) (hb : b ∈ R)
    (hj : j ∈ S) (same : ∀ i ∈ R, B a i=B b i) (split : B a j ≠ B b j) :
    height B R R + 2 ≤ height B S S := by
  let C := mask R * B * mask R
  let D := mask R * B * mask S
  have ld : C.rank < D.rank := by
    have incl : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin := by
      rintro _ ⟨u,rfl⟩
      refine ⟨mask R *ᵥ u,?_⟩
      have opp : mask S * mask R = mask R := by
        simpa only [transpose_mul,(mask_proj R).symm,(mask_proj S).symm] using
          congrArg Matrix.transpose (Global29.nested inc)
      rw [mulVecLin_apply,mulVec_mulVec]
      unfold D
      rw [Matrix.mul_assoc _ (mask S),opp]
      rfl
    by_contra! h
    have z := Submodule.eq_of_le_of_finrank_le incl h
    have r : D.col j ∈ LinearMap.range D.mulVecLin := by
      exact ⟨Pi.single j 1,by simp [mulVec_single]⟩
    rw [← z] at r
    obtain ⟨u,hu⟩ := r
    have eq : C a=C b := by
      funext i
      simp only [C,mul_mask,mask_mul,ha,hb,↓reduceIte]
      split
      next h => exact same i h
      rfl
    have e : C.mulVecLin u a=C.mulVecLin u b := by
      change C a ⬝ᵥ u=C b ⬝ᵥ u
      rw [eq]
    rw [hu] at e
    apply split
    simpa only [D,Matrix.col_apply,mul_mask,mask_mul,hj,ha,hb,↓reduceIte] using e
  have tr : (mask S*B*mask S)ᵀ=mask S*B*mask S := by
    rw [transpose_mul,transpose_mul,sym,(mask_proj S).symm,Matrix.mul_assoc]
  have rm : mask R*(mask S*B*mask S)=D := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Global29.nested inc]
  have l : (mask S*B*mask S)*mask R=Dᵀ := by
    rw [← rm,transpose_mul,tr,(mask_proj R).symm]
  have dd : D*mask R = C := by
    have op : mask S * mask R = mask R := by
      simpa only [transpose_mul,(mask_proj R).symm,(mask_proj S).symm] using
        congrArg Matrix.transpose (Global29.nested inc)
    unfold D
    rw [Matrix.mul_assoc _ (mask S),op]
  have z := frobenius (mask R) (mask S*B*mask S) (mask R)
  rw [rm,l,dd,Matrix.rank_transpose] at z
  change C.rank + 2 ≤ _
  unfold height
  omega

theorem single_class (ref : Fin 29)
    (same : ∀ i ∈ U, ∀ j ∈ S, B i j = B ref j) :
    height B U S ≤ 1 := by
  classical
  let f := (B*mask S).row ref
  let Y : Finset (I → ℚ) := {f}
  have span : Submodule.span ℚ (Set.range (mask U*B*mask S).row) ≤
      Submodule.span ℚ (Y : Set (I → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ U
    · have eq : (mask U*B*mask S).row i=f := by
        funext j
        simp only [f,Matrix.row_apply,mul_mask,mask_mul,hi,↓reduceIte]
        split
        next h => exact same i hi j h
        rfl
      rw [eq]
      exact Submodule.subset_span (by simp [Y])
    have eq : (mask U*B*mask S).row i=0 := by
      funext j
      simp [mul_mask,mask_mul,hi]
    rw [eq]
    exact Submodule.zero_mem _
  rw [height,Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono span).trans ?_
  have bound : Module.finrank ℚ (Submodule.span ℚ (Y:Set (I → ℚ))) ≤ Y.card := by
    simpa using finrank_span_le_card (R:=ℚ) (Y:Set (I → ℚ))
  exact bound.trans (by simp [Y])

theorem old_same (place : Place (gram X) R (g.mat 27) w)
    {i l : Fin 27} (h : g.col i = g.col l) :
    ∀ j ∈ R, defect X (w i) j = defect X (w l) j := by
  intro j hj
  have u := (row_value (U:=R) place i (place.mem i)).trans
    ((congrArg (exposedRow R w) h).trans (row_value place l (place.mem l)).symm)
  simpa only [Matrix.row_apply,mul_mask,mask_mul,hj,place.mem i,place.mem l,↓reduceIte]
    using congrFun u j

theorem incident (place : Place (gram X) R (g.mat 27) w) (new : j ∉ R)
    (x : row (gram X) w j = values v 27) (i : Fin 27) :
    defect X (w i) j = (1+4*v i : ℤ) := by
  have ne : w i ≠ j := fun h => new (h ▸ place.mem i)
  have a : gram X (w i) j = 1+4*v i := congrFun x i
  simp [defect_eq,A,rat,Fibre.shift,ne,a]

theorem gained (place : Place (gram X) R (g.mat 27) w) (new : j ∉ R)
    (x : row (gram X) w j = values v 27)
    {i l : Fin 27} (h : g.col i = g.col l) (split : v i ≠ v l) :
    height (defect X) R R + 2 ≤ height (defect X) (insert j R) (insert j R) := by
  apply rise (by simp [defect,delta]) (Finset.subset_insert j R) (place.mem i)
    (place.mem l) (Finset.mem_insert_self _ _) (old_same place h)
  rw [incident place new x,incident place new x]
  exact_mod_cast (by omega : 1+4*v i ≠ 1+4*v l)

end Upper29.Cover.Ends
