import Global29.MatchModel

/-!
# Moment constraints, valid before computing any column table
-/
namespace Global29.Matching
open Matrix

variable {Y : Array29}

private theorem agree {i : Fin 12} (g : Y*Yᵀ=model) :
    (∑ j, Y (u i) j * Y (u i) j) = 13 := by
  have t : (Y*Yᵀ) (u i) (u i) = model (u i) (u i) := by rw [g]
  rw [Matrix.mul_apply] at t
  simpa [model,u,vecMulVec_apply,d,e] using t

private theorem summed {α β : Type} [Fintype α] [Fintype β]
    (g : Y*Yᵀ=model) (l : α → Row) (r : β → Row) :
    (∑ j, (∑ i,Y (l i) j) * ∑ i,Y (r i) j) = ∑ i, ∑ t, model (l i) (r t) := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← g,Matrix.mul_apply,transpose_apply]

theorem score_sum (g : Y*Yᵀ=model) (w : Weight) :
    (∑ j, cost w (point Y j)) = total w := by
  have k : (∑ j, (point Y j).k) = 156 := by
    simp only [point,uv]
    rw [Finset.sum_comm]
    simp [fun i => agree (i:=i) g]
  have tt : (∑ j, (point Y j).t * (point Y j).t) = 288 := by
    simp only [point]
    rw [summed g u u]
    norm_num [model,diagonal_apply,vecMulVec_apply,u,d,e,Finset.sum_add_distrib]
  have hh : (∑ j, (point Y j).h * (point Y j).h) = 93 := by
    simp only [point]
    rw [summed g s s]
    norm_num [model,diagonal_apply,vecMulVec_apply,s,d,e,Finset.sum_add_distrib]
  have th : (∑ j, (point Y j).t * (point Y j).h) = 36 := by
    simp only [point]
    rw [summed g u s]
    norm_num [model,diagonal_apply,vecMulVec_apply,u,s,d,e]
  simp only [cost,total,Finset.sum_add_distrib,← Finset.mul_sum,k,tt,hh,th,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring
end Global29.Matching
