import Order27.Weights

/-! # Determinant and inverse sum for block diagonals

A block of size r is 4h I + 4 J. A pair of natural numbers p,w
records det D = 4^j p and 4p times the sum of the entries of D⁻¹.
The second invariant is represented by a linear-system witness.
-/
namespace Order27
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Mat ι} {B : Mat κ} {h p w u v : ℕ}

def ones (ι : Type) : Mat ι := vecMulVec 1 1

def dense (h : ℕ) (ι : Type) [DecidableEq ι] : Mat ι :=
  ((4:ℚ) * h) • (1 : Mat ι) + (4:ℚ) • ones ι

def join (A : Mat ι) (B : Mat κ) : Mat (ι ⊕ κ) := fromBlocks A 0 0 B

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem ones_entry (i j : ι) : ones ι i j = 1 := by
  simp [ones,vecMulVec_apply]

omit [Fintype ι] in
theorem dense_entry (h : ℕ) (i j : ι) :
    dense h ι i j = if i = j then (4:ℚ) * h + 4 else 4 := by
  by_cases e : i = j <;> simp [dense,e]

theorem dense_pd (hh : 0 < h) (ι : Type) [DecidableEq ι] : (dense h ι).PosDef := by
  have j : (ones ι).PosSemidef := by
    simpa [ones] using posSemidef_vecMulVec_self_star (1 : ι → ℚ)
  exact (PosDef.one.smul (show (0:ℚ) < 4*h by positivity)).add_posSemidef
    (j.smul (by norm_num : (0:ℚ) ≤ 4))

theorem dense_det (hh : 0 < h) (hr : 0 < Fintype.card ι) :
    (dense h ι).det = (4:ℚ)^Fintype.card ι * factor h (Fintype.card ι) := by
  have ph : (0:ℚ) < h := by exact_mod_cast hh
  have eq : dense h ι = ((4:ℚ)*h) • ((1 : Mat ι) +
      replicateCol Unit ((h:ℚ)⁻¹ • (1 : ι → ℚ)) * replicateRow Unit (1 : ι → ℚ)) := by
    ext i j
    simp [dense, Matrix.mul_apply, mul_add]
    field_simp
  rw [eq, det_smul, det_one_add_replicateCol_mul_replicateRow, mul_pow, factor]
  simp only [dotProduct, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  have hp : (h:ℚ)^Fintype.card ι = (h:ℚ)^(Fintype.card ι - 1) * h :=
    (pow_succ _ _).symm.trans (by rw [Nat.sub_add_cancel hr]) |>.symm
  rw [hp]
  field_simp

theorem dense_mul (h : ℕ) :
    dense h ι *ᵥ (1 : ι → ℚ) = ((4:ℚ)*(h+Fintype.card ι)) • (1 : ι → ℚ) := by
  have t : ones ι *ᵥ (1 : ι → ℚ) = (Fintype.card ι : ℚ) • (1 : ι → ℚ) := by
    ext i
    simp [mulVec, dotProduct]
  rw [dense, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, t,
    smul_smul, ← add_smul, mul_add]

structure Stats (M : Mat ι) (p w : ℕ) : Prop where
  pd : M.PosDef
  det : M.det = (4:ℚ)^Fintype.card ι * p
  solve : ∃ x : ι → ℚ, M *ᵥ x = 1 ∧ (4:ℚ) * p * ∑ i, x i = w

theorem Stats.empty [IsEmpty ι] (A : Mat ι) : Stats A 1 0 := by
  have e : A = 1 := by ext i; exact isEmptyElim i
  refine ⟨e.symm ▸ PosDef.one, by simp, 0, ?_, by simp⟩
  exact funext (fun i => isEmptyElim i)

theorem Stats.dense_block (hh : 0 < h) (hr : 0 < Fintype.card ι) :
    Stats (dense h ι) (factor h (Fintype.card ι)) (mass h (Fintype.card ι)) := by
  let k := (4:ℚ) * (h+Fintype.card ι)
  have pos : 0 < k := by unfold k; positivity
  refine ⟨dense_pd hh ι,dense_det hh hr,k⁻¹ • (1 : ι → ℚ),?_,?_⟩
  · rw [mulVec_smul, dense_mul, smul_smul, inv_mul_cancel₀ pos.ne', one_smul]
  · simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    unfold factor mass k
    push_cast
    field_simp

theorem Stats.joined (a : Stats A p w) (b : Stats B u v) :
    Stats (join A B) (p*u) (p*v+w*u) := by
  obtain ⟨x,ex,wx⟩ := a.solve
  obtain ⟨y,ey,wy⟩ := b.solve
  refine ⟨?_,?_,Sum.elim x y,?_,?_⟩
  · have e := schur_pd a.pd (0 : Matrix ι κ ℚ) B
    simp only [transpose_zero, Matrix.zero_mul, sub_zero] at e
    exact e.mpr b.pd
  · rw [join,det_fromBlocks_zero₂₁,a.det,b.det,Fintype.card_sum,pow_add]
    push_cast
    ring
  · rw [join,fromBlocks_mulVec]
    change Sum.elim (A *ᵥ x + (0 : Matrix ι κ ℚ) *ᵥ y)
      ((0 : Matrix κ ι ℚ) *ᵥ x + B *ᵥ y) = 1
    rw [ex, ey, zero_mulVec, zero_mulVec, add_zero, zero_add]
    funext i
    cases i <;> rfl
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    push_cast
    rw [← wx, ← wy]
    ring

theorem Stats.relabel (a : Stats A p w) (e : κ ≃ ι) :
    Stats (A.submatrix e e) p w := by
  obtain ⟨x,ex,wx⟩ := a.solve
  refine ⟨a.pd.submatrix e.injective,?_,x ∘ e,?_,?_⟩
  · rw [det_submatrix_equiv_self, a.det, Fintype.card_congr e]
  · rw [submatrix_mulVec_equiv]
    have left : x ∘ e ∘ e.symm = x := by ext i; simp
    rw [Function.comp_assoc, left, ex]
    rfl
  · simpa only [Function.comp_apply, Equiv.sum_comp e x] using wx

theorem Stats.inverse_sum (a : Stats A p w) : (4:ℚ) * p * q A 1 1 = w := by
  obtain ⟨x,ex,wx⟩ := a.solve
  have sol : A⁻¹ *ᵥ (1 : ι → ℚ) = x := by
    rw [← ex, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.pd.det_pos.ne'),
      one_mulVec]
  rw [q, sol]
  simpa only [dotProduct,Pi.one_apply,one_mul] using wx

theorem Stats.unshift (a : Stats A p w) (hp : 0 < p) (hw : w < 4*p) :
    (A - ones ι).PosDef ∧
      4 * (A - ones ι).det = (4:ℚ)^Fintype.card ι * ↑(4*p-w) := by
  have id : A - ones ι = shift A 1 1 := by simp [shift,ones]
  have pos : (0:ℚ) < 4*p := by positivity
  have lt : (w:ℚ) < 4*p := by exact_mod_cast hw
  have low : (1:ℚ) * q A 1 1 < 1 := by
    rw [one_mul]
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [a.inverse_sum, mul_one]
    exact lt
  rw [id,shift_det a.pd,a.det, Nat.cast_sub hw.le]
  refine ⟨shift_pd a.pd _ (by norm_num) low, ?_⟩
  push_cast
  rw [← a.inverse_sum]
  ring

end Order27
