import Global29.Projection

/-!
# A two-sided rank restriction valid on every principal subset

For any square sign matrix X of order n and shift d>0 put A=XXᵀ−dI.
For U ⊆ R, let h(U,R) be the rank of A restricted to rows U and
columns R. The score of (U,R) is

  d(2|U| − 2 h(U,R) + h(R,R) − n) − |U|².

Enlarging R cannot decrease the score. Any score on the row side
plus any score on the column side is nonpositive. In particular one
orientation of X satisfies *all* nonpositivity tests simultaneously.
No determinant, coverage, normalization or greedy hypothesis is used.
-/
namespace Global29
open Exact Matrix Overlap

variable {n : ℕ} {U R S V : SetN n} {X : Sq n} {d : ℤ}

theorem rank_factors (B : Q n) :
    ∃ (L : Matrix (Fin n) (Fin B.rank) ℚ) (H : Matrix (Fin B.rank) (Fin n) ℚ), B=L*H := by
  classical
  let V := LinearMap.range B.mulVecLin
  let b : Module.Basis (Fin B.rank) ℚ V := Module.finBasis ℚ V
  let l := V.subtype.comp b.equivFun.symm.toLinearMap
  let h := b.equivFun.toLinearMap.comp B.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' l,LinearMap.toMatrix' h,?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  simp [l,h]

theorem frobenius (A B C : Q n) :
    (A*B).rank + (B*C).rank ≤ (A*B*C).rank + B.rank := by
  obtain ⟨L,H,eq⟩ := rank_factors B
  have left : (A*B).rank ≤ (A*L).rank := by
    conv_lhs => rw [eq,← Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  have right : (B*C).rank ≤ (H*C).rank := by
    conv_lhs => rw [eq,Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  have z := Matrix.rank_mul_ge (A*L) (H*C)
  rw [Fintype.card_fin,← Matrix.mul_assoc,Matrix.mul_assoc A L H,← eq] at z
  exact (Nat.add_le_add left right).trans z

theorem nested (h : U ⊆ R) : mask U * mask R = mask U := by
  ext i j
  rw [mask_mul]
  by_cases hi : i ∈ U
  · simp [mask,Matrix.diagonal_apply,hi,h hi]
  simp [mask,Matrix.diagonal_apply,hi]

noncomputable def height (A : Q n) (U R : SetN n) := (mask U * A * mask R).rank

noncomputable def score (A : Q n) (d : ℤ) (U R : SetN n) : ℤ :=
  d*(2*(U.card:ℤ)-2*height A U R+height A R R-n) - (U.card:ℤ)^2

noncomputable def ceiling (A : Q n) (d : ℤ) (U : SetN n) : ℤ :=
  d*(2*(U.card:ℤ)-2*(mask U*A).rank+A.rank-n) - (U.card:ℤ)^2

theorem full_score (A : Q n) (d : ℤ) (U : SetN n) :
    score A d U Finset.univ = ceiling A d U := by
  have e : mask (Finset.univ : SetN n) = 1 := by
    ext i j
    simp [mask,Matrix.diagonal_apply,Matrix.one_apply]
  simp only [score,ceiling,height,e,Matrix.mul_one,Matrix.one_mul]

theorem score_bound {A : Q n} (sym : Aᵀ=A) (dp : 0 < d) (sub : U ⊆ R) :
    score A d U R ≤ ceiling A d U := by
  have a := frobenius (mask R) A (mask R)
  have flip : (A*mask R).rank = (mask R*A).rank := by
    rw [← Matrix.rank_transpose,transpose_mul,sym,(mask_proj R).symm]
  rw [flip] at a
  have b := frobenius (mask U) (mask R*A) (mask R)
  rw [← Matrix.mul_assoc,nested sub] at b
  unfold score ceiling height
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ dp.le) le_rfl
  omega

theorem score_mono {A : Q n} (sym : Aᵀ=A) (dp : 0 < d) (h : U ⊆ R) (sub : R ⊆ S) :
    score A d U R ≤ score A d U S := by
  let B := mask S * A * mask S
  have bs : Bᵀ=B := by simp [B,transpose_mul,sym,(mask_proj S).symm,Matrix.mul_assoc]
  have z : mask S * mask R = mask R := by
    simpa only [transpose_mul,(mask_proj R).symm,(mask_proj S).symm] using
      congrArg Matrix.transpose (nested sub)
  have eq (W : SetN n) (hw : W ⊆ S) : mask W * B = mask W * A * mask S := by
    unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,nested hw]
  have t := score_bound bs dp h
  simp only [score,ceiling,height,eq R sub,eq U (Finset.Subset.trans h sub)] at t
  rw [Matrix.mul_assoc _ (mask S) (mask R),Matrix.mul_assoc _ (mask S) (mask R),z] at t
  exact t

/-- Orthogonally project onto the kernel vectors supported on U. -/
theorem trimmed (A : Q n) (U : SetN n) :
    ∃ P : Q n, Projection P ∧ Projection (mask U-P) ∧ P*A=0 ∧
      P.trace=(U.card:ℚ)-(mask U*A).rank ∧ mask U*P=P := by
  obtain ⟨W,w,trace,mul,span⟩ := rangeProjection (mask U*A)
  have wm : mask U*W = W := by
    have h : (1-mask U)*(mask U*A) = 0 := by
      rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,(mask_proj U).sq,sub_self,Matrix.zero_mul]
    have e := span _ h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at e
  have mw : W*mask U = W := by
    simpa only [transpose_mul,w.symm,(mask_proj U).symm] using congrArg Matrix.transpose wm
  refine ⟨mask U-W,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [transpose_sub,w.symm,(mask_proj U).symm]
  · rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,wm,mw,w.sq,(mask_proj U).sq,
      sub_self,sub_zero]
  · rw [sub_sub_cancel];exact w
  · rw [Matrix.sub_mul,← mul,← Matrix.mul_assoc,mw,sub_self]
  · rw [Matrix.trace_sub,trace]
    simp [mask,Matrix.trace]
  rw [Matrix.mul_sub,wm,(mask_proj U).sq]

theorem one_energy {Z P Q' : Q n} {q : ℚ} (pos : 0<q)
    (p : Projection P) (s : Projection Q')
    (h : P*delta Z q=0) (k : Q'*delta Zᵀ q=0) :
    q*(P.trace+Q'.trace+(delta Z q).rank-n) ≤ Projection.energy P Z Q' := by
  have low := rank_bound p (send_proj s pos k) h (send_kills k)
  rw [send_trace pos k,send,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at low
  have t := mul_le_mul_of_nonneg_left low pos.le
  rw [mul_add q (n:ℚ),← mul_assoc q q⁻¹,mul_inv_cancel₀ pos.ne',one_mul] at t
  simp only [Projection.energy,Matrix.mul_assoc] at t ⊢
  linarith only [t]

theorem energy_flip (L Z P : Q n) :
    Projection.energy L Zᵀ P = Projection.energy P Z L := by
  rw [Projection.energy,Projection.energy,transpose_transpose,
    Matrix.mul_assoc (L*Zᵀ) P Z,Matrix.trace_mul_comm,← Matrix.mul_assoc]

theorem bound_joint (s : Signs X) (dp : 0<d) (U V : SetN n) :
    ceiling (delta (rat X) d) d U + ceiling (delta (rat X)ᵀ d) d V +
      ((U.card:ℤ)-V.card)^2 ≤ 0 := by
  let Z := rat X
  let q := (d:ℚ)
  have qp : 0<q := by unfold q;exact_mod_cast dp
  obtain ⟨P,p,mp,hp,tp,_⟩ := trimmed (delta Z q) U
  obtain ⟨L,l,ml,hl,tl,_⟩ := trimmed (delta Zᵀ q) V
  have a := one_energy qp p l hp hl
  have b := one_energy (Z:=Zᵀ) qp l p hl (by rw [transpose_transpose,hp])
  have sign (i j) : Z i j * Z i j = 1 := by
    rcases s i j with h|h <;> simp [Z,rat,h]
  have high := (mask_proj U).mono l mp ml Z
  rw [mask_energy U V sign] at high
  rw [energy_flip] at b
  have x := a.trans high
  have y := b.trans high
  rw [tp,tl] at x y
  unfold ceiling
  apply Int.cast_nonpos (R:=ℚ) |>.mp
  push_cast
  unfold q Z at x y
  linarith only [x,y]

#check score_bound
#check score_mono
#check trimmed
#check bound_joint
#print axioms bound_joint
end Global29
