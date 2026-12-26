import Global29.Rect

/-!
# The odd equality case

An odd square sign rectangle loses at least one unit of energy to its
mean. At equality that mean is a rank-one matrix with unit Frobenius
norm. The cubic on the centered part would make the uncentered integer
cubic differ from 28 times the rectangle by −27 times its mean. Thus
the side length divides 27.
-/
namespace Global29
open Exact Matrix Overlap

variable {n : ℕ} {U V : SetN n} {X : Sq n} {P S Z B C H W : Q n}

theorem mean_orthogonal (t : Trim B U P) (a : Anchor B U)
    (l : Trim C V S) (h : Anchor C V)
    (e : H=average U*Z*mask V) (e' : H=mask U*Z*average V) :
    (P*Z*S)ᵀ*H=0 ∧ H*(P*Z*S)ᵀ=0 := by
  constructor
  · rw [e,transpose_mul,transpose_mul,t.proj.symm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P, t.mean a,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]
  have z : P*Z*S*Hᵀ=0 := by
    rw [e',transpose_mul,(avg_proj V).symm,Matrix.mul_assoc _ S,← Matrix.mul_assoc S,
      l.mean h,Matrix.zero_mul,Matrix.mul_zero]
  simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose z

theorem unit_mean 
    (e : H=average U*Z*mask V)
    (unit : Projection.energy (average U) Z (mask V)=1) : H*Hᵀ*H=H := by
  have one : (H*Hᵀ).trace=1 := by
    rw [e,transpose_mul,transpose_mul,(mask_proj V).symm,(avg_proj U).symm]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (average U*Z) (mask V) (mask V),(mask_proj V).sq,
      Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc,(avg_proj U).sq]
    exact unit
  have swap (i j k l : Fin n) : H i l*H k l*H k j = H k l*H k l*H i j := by
    rw [e]
    by_cases a : i ∈ U <;> by_cases b : k ∈ U <;>
      simp [mul_mask,average_mul,a,b]
  ext i j
  conv_rhs => rw [← one_mul (H i j),← one,Matrix.trace,Finset.sum_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => swap i j k l

theorem odd_touch (s : Signs X) (o : Odd U.card) (len : V.card=U.card)
    (t : Trim B U P) (a : Anchor B U) (l : Trim C V S)
    (high : (U.card:ℚ)^2-1 ≤ Projection.energy P (rat X) S) :
    Projection.energy P (rat X) S = (U.card:ℚ)^2-1 ∧
    P*rat X*S=center U*rat X*mask V ∧
    Projection.energy (average U) (rat X) (mask V)=1 := by
  have p : (0:ℚ)<U.card := by exact_mod_cast o.pos
  have up := odd_upper s o V
  rw [len] at up
  have hit := (center_proj U).mono l.proj (t.centered a) l.other (rat X)
  have edge : Projection.energy (center U) (rat X) (mask V) ≤ (U.card:ℚ)^2-1 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [up]
  have eq := le_antisymm (hit.trans edge) high
  have same := le_antisymm hit (edge.trans high)
  refine ⟨eq,mono_eq (center_proj U) l.proj (t.centered a) l.other same,?_⟩
  have all := mask_energy U V (sign_sq s)
  rw [len] at all
  rw [← same] at edge
  rw [same] at eq
  simp only [center,Projection.energy,Matrix.sub_mul,Matrix.trace_sub] at eq all ⊢
  linarith only [eq,all]

theorem shell_plus (cubic : W*Wᵀ*W=(28:ℚ) • W) (unit : H*Hᵀ*H=H)
    (left : Wᵀ*H=0) (right : H*Wᵀ=0) (full : Z=W+H) :
    Z*Zᵀ*Z=(28:ℚ) • Z-(27:ℚ) • H := by
  have other : W*Hᵀ=0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose right
  have other' : Hᵀ*W=0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose left
  rw [full,transpose_add,Matrix.add_mul,Matrix.mul_add W,Matrix.mul_add H,right,other,
    add_zero,zero_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,cubic,unit,
    Matrix.mul_assoc _ Hᵀ W,other',Matrix.mul_zero,add_zero,Matrix.mul_assoc _ Wᵀ H,
    left,Matrix.mul_zero,zero_add,smul_add]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem divides_odd (s : Signs X) (o : Odd U.card) (len : V.card=U.card)
    (low : Projection.energy P (rat X) S = (U.card:ℚ)^2-1)
    (t : Trim B U P) (a : Anchor B U) (l : Trim C V S) (h : Anchor C V)
    (cubic : (P*rat X*S)*(P*rat X*S)ᵀ*(P*rat X*S)=(28:ℚ) • (P*rat X*S)) :
    (U.card:ℤ) ∣ 27 := by
  let W := P*rat X*S
  let Z := rat (shell X U V)
  let H := Z-W
  obtain ⟨_,left,unit⟩ := odd_touch s o len t a l low.ge
  have sign : Signs Xᵀ := fun i j => s j i
  have high : (V.card:ℚ)^2-1 ≤ Projection.energy S (rat Xᵀ) P := by
    change _ ≤ Projection.energy S (rat X)ᵀ P
    rw [energy_flip,low,len]
  have ov : Odd V.card := len.symm ▸ o
  obtain ⟨_,right,_⟩ := odd_touch sign ov len.symm l h t high
  have r : P*rat X*S=mask U*rat X*center V := by
    change S*(rat X)ᵀ*P=center V*(rat X)ᵀ*mask U at right
    simpa only [transpose_mul,transpose_transpose,l.proj.symm,t.proj.symm,(center_proj V).symm,
      (mask_proj U).symm,Matrix.mul_assoc] using congrArg Matrix.transpose right
  have eq : H=average U*rat X*mask V := by
    unfold H Z W
    rw [shell_rat,left,center,Matrix.sub_mul,Matrix.sub_mul,sub_sub_cancel]
  have eq' : H=mask U*rat X*average V := by
    unfold H Z W
    rw [shell_rat,r,center,Matrix.mul_sub,sub_sub_cancel]
  obtain ⟨u,v⟩ := mean_orthogonal t a l h eq eq'
  have full : Z=W+H := by unfold H;abel
  have e := shell_plus cubic (unit_mean eq unit) u v full
  have total : ∑ j ∈ V, (∑ i ∈ U, X i j)^2 = V.card := by
    have g := average_cost (Finset.card_pos.mp o.pos) V (rat X)
    rw [unit,mul_one] at g
    simp only [rat,Matrix.map_apply,Int.coe_castRingHom] at g
    rw [len]
    exact_mod_cast g.symm
  obtain ⟨i,hi⟩ := Finset.card_pos.mp o.pos
  obtain ⟨j,hj⟩ := Finset.card_pos.mp ov.pos
  let m := ∑ k ∈ U, X k j
  have price : m^2=1 := by
    have t' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ V) => sub_nonneg.mpr (odd_sum s o k))).mp
    have sum : (∑ k ∈ V, ((∑ a ∈ U, X a k)^2-1))=0 := by
      rw [Finset.sum_sub_distrib,total,Finset.sum_const,nsmul_eq_mul,mul_one,sub_self]
    exact sub_eq_zero.mp (t' sum j hj)
  let x := 28 * shell X U V i j - (shell X U V*(shell X U V)ᵀ*shell X U V) i j
  have val : U.card*x = 27*m := by
    unfold Z at e
    rw [← shell_cubic] at e
    have he := congrArg (fun A : Q n => A i j) e
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,eq,mul_mask,hj,↓reduceIte,
      average_mul,hi,rat,Matrix.map_apply,Int.coe_castRingHom] at he
    have pos : (U.card:ℚ) ≠ 0 := by exact_mod_cast o.pos.ne'
    apply Int.cast_injective (α:=ℚ)
    unfold x m
    push_cast
    field_simp at he
    linarith only [he]
  refine ⟨x*m,?_⟩
  rw [← mul_assoc,val,mul_assoc,← sq,price,mul_one]

#check divides_odd
#print axioms divides_odd
end Global29
