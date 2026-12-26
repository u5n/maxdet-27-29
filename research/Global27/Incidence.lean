import Global27.Debit
import Global27.Fifteen

/-! # Reading the same-cell and off-cell inequalities from ordinary profiles -/
namespace Global27.Width
open Matrix Order27
variable {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {X : Matrix α β ℚ} {Y : Mat β} {Z : Matrix α γ ℚ} {u : β → γ}

def hits (Z : Matrix α γ ℚ) (b : γ) := (Finset.univ.filter (fun i => Z i b=3)).card

def discount (Z : Matrix α γ ℚ) (b : γ) := 7-hits Z b

structure Incidence (X : Matrix α β ℚ) (Y : Mat β) (Z : Matrix α γ ℚ) (u : β → γ) : Prop where
  atLabel : ∀ i j, X i j = Z i (u j)
  allowed : ∀ i j, X i j = -1 ∨ X i j = 3
  tail : ∀ i j, Y i j+1 = atDiag i j + if u i=u j then 4 else 0

omit [DecidableEq α] [Fintype β] [Fintype γ] in
theorem Incidence.amount (a : Incidence X Y Z u) (j : β) :
    (∑ i, (X i j+1)) = 4*hits Z (u j) := by
  have eq (i) : X i j+1 = if Z i (u j)=3 then (4:ℚ) else 0 := by
    rw [←a.atLabel i j]
    rcases a.allowed i j with e|e <;> norm_num [e]
  simp only [eq,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hits]
  ring

omit [DecidableEq α] [Fintype β] [Fintype γ] in
theorem Incidence.equal (a : Incidence X Y Z u) {i j : β} (e : u i=u j) :
    rest X Y i j = atDiag i j + 4 - 4*(hits Z (u i):ℚ)/7 := by
  have eq (k) : (X k i+1)*(X k j+1) = 4*(X k i+1) := by
    rw [show X k j=X k i by rw [a.atLabel,a.atLabel,e]]
    rcases a.allowed k i with v|v <;> norm_num [v]
  rw [rest,Matrix.of_apply,a.tail,ite_eq_left e]
  simp only [eq,←Finset.mul_sum,a.amount]
  ring

omit [DecidableEq α] [Fintype β] [Fintype γ] in
theorem Incidence.cells (a : Incidence X Y Z u) (pos : (rest X Y).PosDef) :
    Cells (rest X Y) u (discount Z) := by
  refine ⟨pos,?_,?_,?_⟩
  · intro i j e
    have low : (7:ℚ) ≤ hits Z (u i)+discount Z (u i) := by
      exact_mod_cast (show 7 ≤ hits Z (u i)+discount Z (u i) by unfold discount;omega)
    rw [a.equal e,base]
    linarith only [low]
  · intro i j e nz
    have low : (7:ℚ) = hits Z (u i)+discount Z (u i) := by
      exact_mod_cast (show 7 = hits Z (u i)+discount Z (u i) by unfold discount at *;omega)
    rw [a.equal e,base]
    linarith only [low]
  intro i j diff
  have ne : i ≠ j := fun h => diff (congrArg u h)
  have bound (k t) : 0 ≤ X k t+1 := by rcases a.allowed k t with e|e <;> norm_num [e]
  rw [rest,Matrix.of_apply,a.tail,ite_eq_right diff,atDiag,ite_eq_right ne,zero_add]
  exact sub_nonpos.mpr (div_nonneg (Finset.sum_nonneg
    (fun k _ => mul_nonneg (bound k i) (bound k j))) (by norm_num))

omit [DecidableEq α] [Fintype β] [Fintype γ] in
theorem Incidence.due (a : Incidence X Y Z u) (i : β) (p : 0 < discount Z (u i)) :
    obstacle X i=discount Z (u i)/7 := by
  have v : (7:ℚ) = hits Z (u i)+discount Z (u i) := by
    exact_mod_cast (show 7 = hits Z (u i)+discount Z (u i) by unfold discount at *;omega)
  rw [obstacle,a.amount]
  linarith only [v]

theorem Incidence.excluded (a : Incidence X Y Z u) (ha : Fintype.card α=15)
    (hb : Fintype.card β=12) (pos : (fromBlocks (head α) X Xᵀ Y).PosDef) :
    (fromBlocks (head α) X Xᵀ Y).det < 4^26*R^2 := by
  obtain ⟨p,c,e⟩ := eliminate ha X Y pos
  rw [e]
  exact (a.cells p).cap hb (fun _ => Nat.sub_le _ _) a.due c

end Global27.Width
