import Archive27.Compression

/-!
# A sparse corner in the two-sided normal form

The 6 by 6 corner contains at most six negative signs. At equality each
of its rows and columns contains exactly one negative sign. The proof
uses signed sums with explicit parity, so no rounding of an analytic
bound enters the statement.
-/

namespace Archive27.Contrast

open Matrix Finset
open Exact (Sq Signs)

def small (i : Fin 27) : ℤ := if 21 ≤ i.val then 1 else 0

def E : Matrix (Fin 1) (Fin 27) ℤ := Matrix.of fun _ j => small j

def colSum (Y : Sq 27) (j : Fin 27) := (E * Y) 0 j

def cornerSum (Y : Sq 27) := ∑ j, colSum Y j * small j

def colDefects (Y : Sq 27) (j : Fin 27) : ℕ :=
  ∑ i : Fin 27, if 21 ≤ i.val ∧ 21 ≤ j.val ∧ Y i j = -1 then 1 else 0

def defects (Y : Sq 27) : ℕ := ∑ j, colDefects Y j

private theorem six : ∑ i, small i = 6 := by decide +kernel

theorem defects_transpose (Y : Sq 27) : defects Yᵀ = defects Y := by
  unfold defects colDefects
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : 21 ≤ i.val <;> by_cases b : 21 ≤ j.val <;> simp [a,b]

variable {Y : Sq 27} {o : Bool}

theorem col_count (s : Signs Y) (j : Fin 27) :
    2*(colDefects Y j : ℤ) + colSum Y j * small j = 6 * small j := by
  rw [colDefects,colSum,Matrix.mul_apply,Nat.cast_sum,← six,Finset.sum_mul,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases s i j with t|t <;> by_cases e : 21 ≤ i.val <;> by_cases g : 21 ≤ j.val <;>
    simp [E,small,t,e,g]

theorem corner_count (s : Signs Y) : 2*(defects Y : ℤ) + cornerSum Y = 36 := by
  rw [defects,cornerSum,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [col_count s,← Finset.mul_sum,six]
  decide

private theorem even_sum (s : Signs Y) (j : Fin 27) : 2 ∣ colSum Y j := by
  have e : 2 ∣ ∑ i, small i * (Y i j - 1) := by
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    rcases s i j with t|t <;> rw [t] <;> decide
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,six] at e
  unfold colSum
  rw [Matrix.mul_apply]
  simp only [E,Matrix.of_apply]
  omega

set_option maxHeartbeats 50000000 in
private theorem second_moment (m : Model Y o) :
    ∑ j, colSum Y j * colSum Y j = 252 := by
  have entry : (E * winner * Eᵀ) 0 0 = 252 := by decide +kernel
  have e : E * Y * (E * Y)ᵀ = E * winner * Eᵀ := by
    rw [← m.rows]
    simp only [Exact.gram,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← entry,← e,Matrix.mul_apply]
  rfl

private theorem relation (m : Model Y o) :
    ∑ j, colSum Y j * (1 - 4 * small j) = -126 := by
  have fixed : ∀ b : Bool, ∀ i : Fin 3, (E * Fᵀ * T b) 0 i = -42 := by decide +kernel
  have e : E * Y * Fᵀ = E * Fᵀ * T o := by
    rw [Matrix.mul_assoc,m.subspace,Matrix.mul_assoc]
  have c (i : Fin 3) : ∑ j, colSum Y j * F i j = -42 := by
    rw [← fixed o i,← e,Matrix.mul_apply]
    rfl
  have combine : ∀ j : Fin 27, 1 - 4 * small j = F 0 j + F 1 j + F 2 j :=
    by decide +kernel
  simp only [combine,mul_add,Finset.sum_add_distrib,c]
  decide

private def slack (Y : Sq 27) (j : Fin 27) :=
  colSum Y j * colSum Y j + 6 * (colSum Y j * (1 - 4 * small j)) +
    12 * (colSum Y j * small j) + 8

private theorem even_ineq (x : ℤ) (h : 2 ∣ x) : 0 ≤ x*x + 6*x + 8 := by
  have z : x ≤ -4 ∨ -2 ≤ x := by omega
  have t : 0 ≤ (x+2)*(x+4) := by
    rcases z with z|z
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

private theorem slack_nonneg (s : Signs Y) (j : Fin 27) : 0 ≤ slack Y j := by
  have e := even_sum s j
  unfold slack small
  split
  · linarith [even_ineq (-(colSum Y j)) (dvd_neg.mpr e)]
  · linarith [even_ineq (colSum Y j) e]

private theorem slack_sum (m : Model Y o) :
    ∑ j, slack Y j = 12*cornerSum Y - 288 := by
  simp only [slack,Finset.sum_add_distrib,← Finset.mul_sum,second_moment m,relation m]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,cornerSum]
  ring

theorem Model.small_corner (m : Model Y o) : defects Y ≤ 6 := by
  have h : 0 ≤ ∑ j, slack Y j :=
    Finset.sum_nonneg (fun j _ => slack_nonneg m.signs j)
  rw [slack_sum m] at h
  have c := corner_count m.signs
  omega

private theorem positive_count (n : ℕ) (x : ℤ)
    (e : x*x + 6*(x*(1-4*1)) + 12*(x*1) + 8 = 0) (q : 2*(n:ℤ) + x = 6) :
    0 ≤ (n:ℤ) - 1 := by
  by_contra bad
  have h : x = 6 := by omega
  rw [h] at e
  norm_num at e

set_option maxHeartbeats 3000000 in
theorem Model.boundary_column (m : Model Y o) (e : defects Y = 6)
    (j : Fin 27) (hj : 21 ≤ j.val) : colDefects Y j = 1 := by
  have c := corner_count m.signs
  have sum : ∑ k, slack Y k = 0 := by rw [slack_sum m];omega
  have zero (k : Fin 27) : slack Y k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => slack_nonneg m.signs i)).mp sum k
      (Finset.mem_univ _)
  have lower (k : Fin 27) : 0 ≤ (colDefects Y k : ℤ) - small k := by
    by_cases hk : 21 ≤ k.val
    · have sk : small k = 1 := ite_eq_left hk
      have z := zero k
      have t := col_count m.signs k
      rw [slack,sk] at z
      rw [sk,mul_one,mul_one] at t
      rw [sk]
      exact positive_count _ _ z t
    · rw [small,ite_eq_right hk,sub_zero]
      exact Int.natCast_nonneg _
  have tight : ∑ k, ((colDefects Y k : ℤ) - small k) = 0 := by
    rw [Finset.sum_sub_distrib,six,← Nat.cast_sum,← defects,e]
    decide
  have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => lower i)).mp tight j
    (Finset.mem_univ _)
  rw [small,ite_eq_left hj] at eq
  omega

theorem Model.boundary (m : Model Y o) (e : defects Y = 6)
    (j : Fin 27) (hj : 21 ≤ j.val) :
    colDefects Y j = 1 ∧ colDefects Yᵀ j = 1 :=
  ⟨m.boundary_column e j hj,
    m.transpose.boundary_column ((defects_transpose Y).trans e) j hj⟩

#print axioms Model.small_corner
#print axioms Model.boundary

end Archive27.Contrast
