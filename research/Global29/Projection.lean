import Overlap.Main
import Catalogue29.Smaller

/-!
# Centered sign rectangles

For a class of t equal columns of the opposite shifted Gram, take any
set of m rows. Center these rows over those t positions. If their
centered rank is b, then (m−1)t ≤ 28(b+1).

The projection argument is rational. The first proof is the construction
in Overlap.Rank with the identity on the projected image also recorded.
-/

namespace Global29
open Matrix Exact Fibre Overlap

variable {n : ℕ}

theorem rangeProjection (A : Q n) :
    ∃ R : Q n, Projection R ∧ R.trace = A.rank ∧ R * A = A ∧
      ∀ P : Q n, P * A = 0 → P * R = 0 := by
  classical
  let V := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) ℚ V := Module.finBasis ℚ V
  let L := V.subtype.comp b.equivFun.symm.toLinearMap
  let U := LinearMap.toMatrix' L
  have val (v : Fin A.rank → ℚ) : U *ᵥ v = L v := LinearMap.toMatrix'_mulVec L v
  have inj : Function.Injective U.mulVec := by
    intro v w h
    rw [val,val] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  have pd : (Uᵀ * U).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self U inj
  have d := isUnit_iff_ne_zero.mpr pd.det_pos.ne'
  let B := Uᵀ * U
  have sym : Bᵀ = B := by simp [B]
  have elim : (U * B⁻¹ * Uᵀ) * U = U := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    change U * (B⁻¹ * B) = U
    rw [nonsing_inv_mul _ d,Matrix.mul_one]
  refine ⟨U * B⁻¹ * Uᵀ,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [transpose_mul,transpose_mul,transpose_transpose,transpose_nonsing_inv,sym,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,elim]
  · rw [trace_mul_comm,← Matrix.mul_assoc]
    change (B * B⁻¹).trace = _
    rw [mul_nonsing_inv _ d,trace_one,Fintype.card_fin]
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    have mem : A *ᵥ v ∈ V := ⟨v,rfl⟩
    let w := b.equivFun ⟨A *ᵥ v,mem⟩
    have equ : U *ᵥ w = A *ᵥ v := by
      rw [val]
      change (b.equivFun.symm w).val = _
      rw [show b.equivFun.symm w = ⟨A *ᵥ v,mem⟩ from b.equivFun.symm_apply_apply _]
    rw [← Matrix.mulVec_mulVec,← equ,Matrix.mulVec_mulVec,elim]
  intro P hit
  have z : P * U = 0 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec,val,Matrix.zero_mulVec]
    have mem : L v ∈ V := (b.equivFun.symm v).property
    obtain ⟨w,hw⟩ := mem
    rw [← hw,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hit,Matrix.zero_mulVec]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,z,Matrix.zero_mul,Matrix.zero_mul]

theorem complement {P : Q n} (p : Projection P) : Projection (1-P) := by
  constructor
  · rw [transpose_sub,transpose_one,p.symm]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,p.sq,sub_self,sub_zero]

theorem zero_proj : Projection (0 : Q n) := ⟨transpose_zero,Matrix.zero_mul _⟩

theorem center_cost {X P : Q n} {T : SetN n}
    (p : Projection P) {d : ℚ} (dpos : 0 < d)
    (ht : center T * delta Xᵀ d = 0) :
    Projection.energy P X (center T) ≤ d * (P * (X * center T)).rank := by
  obtain ⟨R,r,e,ra,z⟩ := rangeProjection (P * (X * center T))
  have vanish : (1-P) * (P * (X * center T)) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,p.sq,sub_self,Matrix.zero_mul]
  have rp : R * P = R := by
    have h := (complement p).reverse r (z _ vanish)
    rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,eq_comm] at h
  rw [← Matrix.mul_assoc,rp] at ra
  have nonneg := r.product (complement (send_proj (center_proj T) dpos ht))
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,sub_nonneg,e,send,Matrix.mul_smul,
    ← Matrix.mul_assoc,ra,Matrix.trace_smul,smul_eq_mul,inv_mul_le_iff₀ dpos] at nonneg
  rw [Projection.energy,Matrix.mul_assoc P X]
  exact nonneg

theorem all_energy {X : Q n} {T : SetN n} (t : T.Nonempty)
    {d : ℚ} (dpos : 0 < d) (ht : center T * delta Xᵀ d = 0) :
    Projection.energy 1 X (center T) = d * ((T.card:ℚ)-1) := by
  have h := send_trace dpos ht
  rw [trace_center t,send,Matrix.trace_smul,smul_eq_mul] at h
  rw [Projection.energy,Matrix.one_mul,← h,← mul_assoc,mul_inv_cancel₀ dpos.ne',one_mul]

theorem rectangle_bound {X : Q n} {U T : SetN n} (t : T.Nonempty)
    (s : ∀ i j, X i j * X i j = 1)
    {d : ℚ} (dpos : 0 < d) (ht : center T * delta Xᵀ d = 0) :
    (U.card:ℚ)*T.card ≤
      ((n:ℚ)-d)*T.card + d*((mask U * (X * center T)).rank + (1:ℚ)) := by
  have h := center_cost (mask_proj U) dpos ht
  have all := all_energy t dpos ht
  have unit : mask (Finset.univ : SetN n) = 1 := by
    ext i j
    simp [mask,diagonal_apply,Matrix.one_apply]
  have z := mask_energy Finset.univ T s
  rw [unit,Finset.card_univ,Fintype.card_fin] at z
  have mono := (show Projection (1 : Q n) by rw [← unit];exact mask_proj _).mono
    (average_proj T) (complement (mask_proj U))
    (show Projection (mask T - center T - (mask T - center T)) by rw [sub_self];exact zero_proj)
    X
  have sub (A : Q n) : Projection.energy A X (mask T - center T) =
      Projection.energy A X (mask T) - Projection.energy A X (center T) := by
    rw [Projection.energy,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
    rfl
  rw [sub,sub,mask_energy U T s,z,all] at mono
  linarith only [h,mono]

abbrev I := Fin 29
abbrev FSet := SetN 29

def centeredRows (X : Sq 29) (T : FSet) := rat X * center T

theorem rectangle {X : Sq 29} (s : Signs X) {U T : FSet}
    (ht : Class (gram Xᵀ) 28 T) :
    U.card*T.card ≤ T.card + 28*((mask U * centeredRows X T).rank + 1) := by
  by_cases t : T.Nonempty
  · have x (i j : I) : rat X i j * rat X i j = 1 := by
      rcases s i j with e|e <;> simp [rat,e]
    have z : center T * delta (rat X)ᵀ 28 = 0 := killed ht
    have b := rectangle_bound (U:=U) t x (by decide : (0:ℚ)<28) z
    norm_num at b
    unfold centeredRows
    exact_mod_cast b
  simp [Finset.not_nonempty_iff_eq_empty.mp t]

#check rectangle
#print axioms rectangle
end Global29
