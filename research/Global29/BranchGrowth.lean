import Global29.BranchKernel
import Cover.Fan
import Cover.Divide

/-!
# Rank increase witnessed by an arbitrary old null relation
-/
namespace Global29.Branch
open Exact Matrix Overlap Upper29 Upper29.Cover Upper29.Cover.Ends Upper29.Cover.Sprint
open scoped Matrix

variable {g : Raw} {X : Sq 29} {a : Branch} {S : FSet} {j : I}
    {w : Fin 27 → I} {b : Input}

private theorem accumulated (c : Page.Cap g b 27) {i : ℕ} (h : i ≤ 27) :
    wide b i % (R-1) = sumD b i ∧ sumD b i ≤ 13*i := by
  induction i with
  | zero => simp [wide,sumD]
  | succ i ih =>
    obtain ⟨e,up⟩ := ih (by omega)
    have lim := (digit_spec c h).2
    have split : wide b i*R + Sprint.digit b i =
        (wide b i + Sprint.digit b i)+(R-1)*wide b i := by unfold R;omega
    rw [wide_step,split,Nat.add_mul_mod_self_left,Nat.add_mod (wide b i) (Sprint.digit b i),e,
      Nat.mod_eq_of_lt (show Sprint.digit b i < R-1 by unfold R;omega),sumD]
    constructor
    · rw [Nat.mod_eq_of_lt];unfold R;omega
    omega

private theorem paid (c : Page.Cap g b 27) (a : Branch) {i : ℕ} (h : i ≤ 27) :
    4*(inner a.vector b i : ℤ) - 36893488147419103232*(sumD b i:ℤ) =
      27*Upper29.total a.coeff i + Upper29.total (fun k => a.coeff k * (1+4*b k)) i := by
  induction i with
  | zero => simp [inner,sumD,Upper29.total]
  | succ i ih =>
    have at_i : (input a.vector i:ℤ) = a.coeff i+9223372036854775808 := by
      rw [coeff,ite_eq_left (show i < 27 from h),unpack,input,sub_add_cancel]
    rw [inner,sumD,Upper29.total,Upper29.total,Int.natCast_add,Int.natCast_add,Int.natCast_mul,
      at_i,(digit_spec c h).1]
    linarith only [ih (by omega)]

private theorem flat_of_zero (c : Page.Cap g b 27) (balanced : Upper29.total a.coeff 27=0)
    (zero : (∑ i : Fin 27, (a.coeff i : ℚ) * ((1+4*b i:ℤ):ℚ))=0) :
    a.flat (tag b 27) = true := by
  have z : Upper29.total (fun i => a.coeff i * (1+4*b i)) 27=0 := by
    rw [Upper29.total_fin]
    exact_mod_cast zero
  have h := paid c a le_rfl
  rw [balanced,z] at h
  rw [flat,spread_word c,Ends.tap_last c,beq_iff_eq]
  change inner a.vector b 27 = 9223372036854775808 * (wide b 27 % (R-1))
  rw [(accumulated c le_rfl).1]
  omega

/-- Unchanged ranks would put the new masked column into the
old column space, hence every old relation would still hold. -/
private theorem rank_jump (sym : (defect X)ᵀ=defect X) (_new : j ∉ S)
    (l : (I → ℚ) → ℚ)
    (old : ∀ u, l ((square X S) *ᵥ u) = 0)
    (extra : l ((mask S * defect X * mask (insert j S)).col j) ≠ 0) :
    height (defect X) S S + 2 ≤ height (defect X) (insert j S) (insert j S) := by
  let T := insert j S
  have inc : S ⊆ T := Finset.subset_insert j S
  let C := square X S
  let D := mask S * defect X * mask T
  have op : mask T * mask S = mask S := by
    simpa only [transpose_mul,(mask_proj S).symm,(mask_proj T).symm] using
      congrArg Matrix.transpose (Global29.nested inc)
  have dd : D*mask S = C := by
    unfold D
    rw [Matrix.mul_assoc _ (mask T),op]
    rfl
  have ld : C.rank < D.rank := by
    have incl : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin := by
      rintro _ ⟨u,rfl⟩
      exact ⟨mask S *ᵥ u,by rw [mulVecLin_apply,mulVec_mulVec,dd,mulVecLin_apply]⟩
    by_contra! h
    have z := Submodule.eq_of_le_of_finrank_le incl h
    have r : D.col j ∈ LinearMap.range D.mulVecLin := by
      exact ⟨Pi.single j 1,by simp [mulVec_single]⟩
    rw [← z] at r
    obtain ⟨u,hu⟩ := r
    exact extra ((congrArg l hu).symm.trans (old u))
  have tr : (square X T)ᵀ=square X T := by
    rw [square,transpose_mul,transpose_mul,sym,(mask_proj T).symm,Matrix.mul_assoc]
  have rm : mask S*square X T=D := by
    rw [square,← Matrix.mul_assoc,← Matrix.mul_assoc,Global29.nested inc]
  have u : square X T*mask S=Dᵀ := by
    rw [← rm,transpose_mul,tr,(mask_proj S).symm]
  have z := frobenius (mask S) (square X T) (mask S)
  rw [rm,u,dd,Matrix.rank_transpose] at z
  change C.rank + 2 ≤ (square X T).rank
  omega

theorem gain (old : a.mark.works g 27 = true) (pt : a.point<27)
    (anchor : g.col a.point=[]) (balanced : Upper29.total a.coeff 27=0)
    (kill : ∀ i < 27, applySparse a.coeff (g.col i) = 0)
    (new : j ∉ S) (place : Place (gram X) S (g.mat 27) w)
    (h : Page.Cap g b 27) (x : Upper29.row (gram X) w j = values b 27)
    (live : a.flat (tag b 27) ≠ true) :
    a.k+3 ≤ height (defect X) (insert j S) (insert j S) := by
  let l (u : I → ℚ) := ∑ i : Fin 27, (a.coeff i:ℚ) * u (w i)
  have lower : a.k+1 ≤ height (defect X) S S :=
    (TrialRows.read (m:=a.mark) pt anchor old).lower place
  refine (Nat.add_le_add_right lower 2).trans (rank_jump (by simp [defect,delta]) new l ?_ ?_)
  · intro u
    have col (v : I) : ∑ i : Fin 27, (a.coeff i:ℚ)*square X S (w i) v = 0 := by
      by_cases hv : v ∈ S
      · obtain ⟨t,rfl⟩ := (place.range v).mp hv
        have eq := contrast_dot (a:=⟨a.point,pt⟩) place anchor a.coeff
          (fun i hi => ite_eq_right (not_lt.mpr hi)) t
        have sm : ∑ i : Fin 27, (a.coeff i:ℚ) = 0 := by
          rw [Upper29.total_fin] at balanced
          exact_mod_cast balanced
        simpa only [contrast,sm,ite_self,sub_zero,kill t t.isLt,Int.cast_zero,mul_zero] using eq
      simp [square,mul_mask,hv]
    simp only [l,Matrix.mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,col,zero_mul,Finset.sum_const_zero]
  intro zero
  apply live
  apply flat_of_zero h balanced
  simpa only [l,Matrix.col_apply,mul_mask,mask_mul,Finset.mem_insert_self,place.mem,
    ↓reduceIte,incident place new x] using zero

#print axioms gain
end Global29.Branch
