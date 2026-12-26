import Order27.Energy

/-! # Schur complement of the fixed 15-by-15 minor 28I−J -/
namespace Global27.Width
open Matrix Order27
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def plain (α : Type) [DecidableEq α] : Mat α := (28:ℚ) • (1 : Mat α)

def head (α : Type) [DecidableEq α] : Mat α := plain α - ones α

theorem plain_pd (α : Type) [Fintype α] [DecidableEq α] : (plain α).PosDef :=
  PosDef.one.smul (by norm_num : (0:ℚ) < 28)

theorem at_one (hc : Fintype.card α=15) :
    q (plain α) 1 1 = 15/28 := by
  have s : plain α *ᵥ ((1/28:ℚ) • (1 : α → ℚ)) = 1 := by
    rw [plain,smul_mulVec,one_mulVec,smul_smul]
    norm_num
  rw [q,solution_unique (plain_pd _) s]
  norm_num [dotProduct,hc]

theorem head_facts (hc : Fintype.card α=15) :
    (head α).PosDef ∧ (head α).det = 28^14*13 := by
  have e : head α = shift (plain α) 1 1 := by rw [shift,one_smul];rfl
  rw [e]
  refine ⟨shift_pd (plain_pd _) _ (by norm_num) (by rw [at_one hc];norm_num),?_⟩
  rw [shift_det (plain_pd _),at_one hc,plain,det_smul,hc,Matrix.det_one]
  norm_num

theorem inverse_head (hc : Fintype.card α=15) (x y : α → ℚ) :
    q (head α) x y = (x ⬝ᵥ y)/28 + (∑ i, x i)*(∑ i, y i)/364 := by
  let z := fun i => y i*(1/28)+(∑ i, y i)*(1/364)
  have s : head α *ᵥ z=y := by
    rw [head,plain,sub_mulVec,smul_mulVec,one_mulVec,ones_action]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,one_dotProduct,z,
      Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    norm_num
    ring
  rw [q,solution_unique (head_facts hc).1 s]
  simp only [dotProduct,z,mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul]
  ring

def obstacle (X : Matrix α β ℚ) (i : β) :=
  1-(∑ k, (X k i+1))/28

def rest (X : Matrix α β ℚ) (Y : Mat β) : Mat β :=
  Matrix.of fun i j => Y i j+1-(∑ k, (X k i+1)*(X k j+1))/28

omit [Fintype β] [DecidableEq β] in
theorem remaining (hc : Fintype.card α=15) (X : Matrix α β ℚ) (Y : Mat β) :
    Y - Xᵀ * (head α)⁻¹ * X = shift (rest X Y) (obstacle X) (28/13) := by
  rw [Matrix.mul_assoc]
  ext i j
  have eq : (Xᵀ * ((head α)⁻¹ * X)) i j =
      q (head α) (fun k => X k i) (fun k => X k j) := by
    rw [q,dotProduct,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => rfl)
  rw [Matrix.sub_apply,eq,inverse_head hc]
  simp only [shift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,rest,
    Matrix.of_apply,obstacle,dotProduct,add_mul,mul_add,one_mul,mul_one,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
  norm_num
  ring

theorem eliminate (hc : Fintype.card α=15) (X : Matrix α β ℚ) (Y : Mat β)
    (pd : (fromBlocks (head α) X Xᵀ Y).PosDef) :
    (rest X Y).PosDef ∧ 0 < 13-28*q (rest X Y) (obstacle X) (obstacle X) ∧
    (fromBlocks (head α) X Xᵀ Y).det =
      28^14*(rest X Y).det*(13-28*q (rest X Y) (obstacle X) (obstacle X)) := by
  have h := (head_facts hc).1
  have p := (schur_pd h X Y).mp pd
  rw [remaining hc] at p
  have q0 : (vecMulVec (obstacle X) (obstacle X)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (obstacle X)
  have a := p.add_posSemidef (q0.smul (show (0:ℚ)≤28/13 by norm_num))
  rw [shift,sub_add_cancel] at a
  have z := p.det_pos
  rw [shift_det a] at z
  have j := pos_of_mul_pos_right z a.det_pos.le
  refine ⟨a,by linarith,?_⟩
  rw [schur_det h,remaining hc,shift_det a,(head_facts hc).2]
  ring

end Global27.Width
