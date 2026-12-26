import Panel26.Basic

/-!
# Half column sums and the complementary matrix for a 26-row panel
-/

namespace Panel26.Anchor
open Exact Finset
open Matrix hiding col
open Exact.Panel (col inner)

structure Data (X : Sq 29) (T : SetN 29) : Prop where
  signs : Signs X
  size : T.card = 26
  plain : Flat.Plain (gram X) T 1

def b (X : Sq 29) (T : SetN 29) : Row := fun i => col X T i / 2

def u (X : Sq 29) (T : SetN 29) : Sq 29 :=
  Matrix.of fun i j => inner X T i j / 2

def B (X : Sq 29) (T : SetN 29) : Sq 29 :=
  Matrix.of fun i j => (if i=j then 14 else 0) - u X T i j

variable {X : Sq 29} {T : SetN 29} {i j : I}

theorem Data.entry (h : Data X T) (hi : i ∈ T) (hj : j ∈ T) :
    gram X i j = (if i=j then 28 else 0) + 1 := by
  by_cases e : i=j
  · subst j;rw [gram_diag h.signs,ite_eq_left rfl];decide
  · rw [h.plain i hi j hj e,ite_eq_right e,zero_add]

theorem Data.two_b (h : Data X T) (i : I) : 2 * b X T i = col X T i := by
  have p : 2 ∣ ∑ k ∈ T, (X k i - 1) := by
    apply Finset.dvd_sum
    intro k _
    rcases h.signs k i with z|z <;> rw [z] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_const,h.size,nsmul_eq_mul] at p
  unfold b col
  omega

theorem Data.two_u (h : Data X T) (i j : I) : 2 * u X T i j = inner X T i j := by
  have p : 2 ∣ ∑ k ∈ T, (X k i * X k j - 1) := by
    apply Finset.dvd_sum
    intro k _
    rcases pm_mul (h.signs k i) (h.signs k j) with z|z <;> rw [z] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_const,h.size,nsmul_eq_mul] at p
  simp only [u,Matrix.of_apply,inner]
  omega

theorem Data.bound (h : Data X T) (i : I) : |b X T i| ≤ 13 := by
  have q : |col X T i| ≤ 26 := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    have p (k : I) (_ : k ∈ T) : |X k i| = 1 := by
      rcases h.signs k i with z|z <;> rw [z] <;> decide
    rw [Finset.sum_congr rfl p,Finset.sum_const,h.size]
    decide
  rw [← h.two_b,mul_comm,abs_mul,abs_of_pos (by decide : 0 < (2:ℤ))] at q
  omega

theorem u_symm (X : Sq 29) (T : SetN 29) (i j : I) : u X T i j = u X T j i := by
  simp only [u,Matrix.of_apply,inner,mul_comm]

theorem symmetric (X : Sq 29) (T : SetN 29) (i j : I) : B X T i j = B X T j i := by
  simp only [B,Matrix.of_apply,eq_comm,u_symm]

theorem B_transpose (X : Sq 29) (T : SetN 29) : (B X T)ᵀ = B X T :=
  Matrix.ext fun i j => symmetric X T j i

theorem Data.diag (h : Data X T) (i : I) : B X T i i = 1 := by
  have e (k : I) : X k i * X k i = 1 := pm_sq (h.signs k i)
  simp [B,u,inner,e,h.size]

theorem Data.parity (h : Data X T) (i j : I) :
    2 ∣ B X T i j - (1 + b X T i + b X T j) := by
  have d : 4 ∣ ∑ k ∈ T, (1 - X k i - X k j + X k i * X k j) := by
    apply Finset.dvd_sum
    intro k _
    rcases h.signs k i with v|v <;> rcases h.signs k j with w|w <;>
      rw [v,w] <;> decide
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    h.size,nsmul_eq_mul] at d
  change 4 ∣ (26:ℕ) * (1:ℤ) - col X T i - col X T j + inner X T i j at d
  rw [← h.two_b,← h.two_b,← h.two_u] at d
  simp only [B,Matrix.of_apply]
  split <;> omega

end Panel26.Anchor
