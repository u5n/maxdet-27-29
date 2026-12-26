import Panel26.AnchorDefs

/-!
# The integral order-29 complementary matrix identities

For the selected rows Y, write u = YᵀY / 2 and b = Yᵀ1 / 2.
Using YYᵀ = 28I + J gives u² = 14u + bbᵀ and ub = 27b.
Thus B = 14I − u satisfies B² = 14B + bbᵀ and Bb = −13b.
-/

namespace Panel26.Anchor
open Exact Finset
open Matrix hiding col
open Exact.Panel (col inner)

variable {X : Sq 29} {T : SetN 29} {i j : I}

theorem Data.line (h : Data X T) (hi : i ∈ T) :
    ∑ k, X i k * b X T k = 27 := by
  have e (k : I) : 2 * (X i k * b X T k) = X i k * col X T k := by
    rw [← h.two_b,mul_left_comm]
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  simp only [Finset.mul_sum,e]
  rw [Exact.Panel.weight,Flat.weight,Finset.sum_congr rfl (fun _ => h.entry hi)]
  norm_num [Finset.sum_add_distrib,hi,h.size]

theorem Data.mass (h : Data X T) : ∑ k, b X T k ^ 2 = 351 := by
  have e (k : I) : 2 * b X T k ^ 2 = ∑ i ∈ T, X i k * b X T k := by
    rw [sq,← mul_assoc,h.two_b,← Finset.sum_mul];rfl
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  simp only [Finset.mul_sum,e]
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun _ => h.line),Finset.sum_const,h.size]
  decide

theorem Data.transform (h : Data X T) (hi : i ∈ T) (j : I) :
    ∑ k, X i k * u X T k j = 14 * X i j + b X T j := by
  have t : ∑ k, X i k * inner X T k j = ∑ l ∈ T, gram X i l * X l j := by
    simp only [inner,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rfl
  have p : ∑ l ∈ T, gram X i l * X l j = 28 * X i j + col X T j := by
    rw [Finset.sum_congr rfl (fun l hl => congrArg (· * X l j) (h.entry hi hl))]
    simp [col,add_mul,ite_mul,Finset.sum_add_distrib,hi]
  have e (k : I) : 2 * (X i k * u X T k j) = X i k * inner X T k j := by
    rw [← h.two_u,mul_left_comm]
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  simp only [Finset.mul_sum,e]
  rw [t,p,← h.two_b]
  ring

theorem Data.act (h : Data X T) (i : I) (v : Row) :
    2 * (∑ k, u X T i k * v k) = ∑ l ∈ T, X l i * (∑ k, X l k * v k) := by
  simp only [Finset.mul_sum,← mul_assoc,h.two_u,inner,Finset.sum_mul]
  exact Finset.sum_comm

theorem Data.u_b (h : Data X T) (i : I) : ∑ k, u X T i k * b X T k = 27 * b X T i := by
  have e := h.act i (b X T)
  rw [Finset.sum_congr rfl (fun l hl => congrArg (X l i * ·) (h.line hl)),
    ← Finset.sum_mul,← Exact.Panel.col,← h.two_b] at e
  omega

theorem Data.u_square (h : Data X T) (i j : I) :
    ∑ k, u X T i k * u X T k j = 14 * u X T i j + b X T i * b X T j := by
  have e := h.act i (fun k => u X T k j)
  have q (l : I) (hl : l ∈ T) : X l i * (∑ k, X l k * u X T k j) =
      14 * (X l i * X l j) + X l i * b X T j := by
    rw [h.transform hl];ring
  rw [Finset.sum_congr rfl q,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,← Exact.Panel.inner,← Exact.Panel.col,← h.two_u,← h.two_b] at e
  linarith only [e]

theorem Data.eigen (h : Data X T) (i : I) : ∑ k, B X T i k * b X T k = -13 * b X T i := by
  simp only [B,Matrix.of_apply,sub_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,h.u_b]
  ring

theorem Data.square (h : Data X T) (i j : I) :
    ∑ k, B X T i k * B X T k j = 14 * B X T i j + b X T i * b X T j := by
  simp only [B,Matrix.of_apply,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,h.u_square]
  ring

theorem Data.norm (h : Data X T) (i : I) : ∑ k, B X T i k ^ 2 = 14 + b X T i ^ 2 := by
  have p (k : I) : B X T i k ^ 2 = B X T i k * B X T k i := by
    rw [sq,symmetric X T k i]
  simp only [p,h.square,h.diag,mul_one,sq (b X T i)]

theorem Data.matrix_square (h : Data X T) :
    B X T * B X T = (14:ℤ) • B X T + vecMulVec (b X T) (b X T) := by
  ext i j
  exact h.square i j

theorem Data.matrix_eigen (h : Data X T) :
    B X T *ᵥ b X T = (-13:ℤ) • b X T := by
  funext i
  exact h.eigen i

#print axioms Data.mass
#print axioms Data.norm
#print axioms Data.matrix_square
#print axioms Data.matrix_eigen

end Panel26.Anchor
