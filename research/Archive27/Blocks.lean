import Archive27.Incidence

/-!
# Sums on the four blocks in a normalized order-27 matrix
-/

namespace Archive27.Contrast.Blocks

open Matrix Finset
open Exact (Sq Signs gram)

abbrev I := Fin 27
abbrev J := Fin 3
abbrev V := I → ℤ

def B (g : J) (i : I) : ℤ := if i.val / 7 = g.val then 1 else 0
def big (i : I) := 1 - small i

def part (v : V) (g : J) := ∑ i, B g i * v i
def total (v : V) := ∑ i, big i * v i
def tailSum (v : V) := ∑ i, small i * v i
def x (Y : Sq 27) (i : I) := tailSum (Y i)

theorem B_sum : ∀ g : J, ∑ i, B g i = 7 := by decide +kernel

theorem small_sum : ∑ i, small i = 6 := by decide +kernel

theorem big_sum : ∑ i, big i = 21 := by decide +kernel

theorem B_combine : ∀ i : I, B 0 i + B 1 i + B 2 i = big i := by decide +kernel

theorem B_F : ∀ g : J, ∀ i : I, B g i = F g i + small i := by decide +kernel

theorem B_lt {i : I} {g : J} (h : i.val / 7 = g.val) : i.val < 21 := by omega

theorem exists_B {i : I} (h : i.val < 21) : ∃ g : J, i.val / 7 = g.val :=
  ⟨⟨i.val/7,by omega⟩,rfl⟩

theorem combined (v : V) : total v = part v 0 + part v 1 + part v 2 := by
  simp only [total,part,← Finset.sum_add_distrib,← add_mul,B_combine]

theorem all (v : V) : ∑ j, v j = total v + tailSum v := by
  simp only [total,tailSum,← Finset.sum_add_distrib,← add_mul,big,sub_add_cancel,one_mul]

theorem x_col (Y : Sq 27) (i : I) : x Y i = colSum Yᵀ i := by
  rw [x,tailSum,colSum,Matrix.mul_apply]
  rfl

theorem x_tail (Y : Sq 27) : tailSum (x Y) = cornerSum Y := by
  simp only [tailSum,x,cornerSum,colSum,Matrix.mul_apply,E,of_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {Y : Sq 27} {o : Bool}

theorem x_even (s : Signs Y) (i : I) : 2 ∣ x Y i := by
  have a : 2 ∣ ∑ j, small j * (Y i j - 1) := by
    apply Finset.dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    rcases s i j with h|h <;> rw [h] <;> decide
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,small_sum] at a
  unfold x tailSum
  omega

theorem x_count (s : Signs Y) (i : I) (h : 21 ≤ i.val) :
    2 * (colDefects Yᵀ i : ℤ) + x Y i = 6 := by
  have e := col_count (Exact.trans_sign s) i
  rw [small,ite_eq_left h,mul_one,mul_one] at e
  rwa [x_col]

theorem part_bound (s : Signs Y) (i : I) (g : J) : part (Y i) g ≤ 7 := by
  rw [part,← B_sum g]
  apply Finset.sum_le_sum
  intro j _
  rcases s i j with e|e <;> unfold B <;> split <;> rw [e] <;> decide

theorem part_max (s : Signs Y) (i : I) (g : J) (u : part (Y i) g = 7)
    {j : I} (hj : j.val / 7 = g.val) : Y i j = 1 := by
  have nonneg (k : I) : 0 ≤ B g k - B g k * Y i k := by
    rcases s i k with e|e <;> unfold B <;> split <;> rw [e] <;> decide
  have z : ∑ k, (B g k - B g k * Y i k) = 0 := by
    rw [Finset.sum_sub_distrib,B_sum,← part,u,sub_self]
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nonneg k)).mp z j
    (Finset.mem_univ _)
  rw [B,ite_eq_left hj,one_mul] at t
  omega

theorem part_row (m : Model Y o) (i : I) (g : J) :
    part (Y i) g = x Y i + (Fᵀ * T o) i g := by
  rw [← m.subspace,Matrix.mul_apply,add_comm,part,x,tailSum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [B_F,Matrix.transpose_apply];ring

theorem action_big (o : Bool) (i : I) (g a : J) (h : i.val / 7 = a.val) :
    (Fᵀ * T o) i g = T o a g := by
  have e (b : J) : F b i = if b = a then 1 else 0 := by
    simp only [F,cell,Matrix.of_apply,h,Fin.ext_iff,ite_eq_right (show a.val ≠ 3 by omega)]
  simp [Matrix.mul_apply,e,ite_mul]

theorem action_small (o : Bool) (i : I) (g : J) (h : 21 ≤ i.val) :
    (Fᵀ * T o) i g = -7 := by
  have e : ∀ b : Bool, ∀ u : I × J,
      21 ≤ u.1.val → (Fᵀ * T b) u.1 u.2 = -7 := by decide +kernel
  exact e o (i,g) h

theorem T_diag : ∀ o : Bool, ∀ a : J, T o a a = 7 := by decide +kernel

theorem T_sum : ∀ o : Bool, ∀ a : J,
    T o a 0 + T o a 1 + T o a 2 = 7 := by decide +kernel

theorem total_big (m : Model Y o) (i : I) (hi : i.val < 21) :
    total (Y i) = 3 * x Y i + 7 := by
  obtain ⟨a,ha⟩ := exists_B hi
  rw [combined]
  simp only [part_row m,action_big o i _ a ha]
  linarith only [T_sum o a]

theorem total_small (m : Model Y o) (i : I) (hi : 21 ≤ i.val) :
    total (Y i) = 3 * x Y i - 21 := by
  rw [combined]
  simp only [part_row m,action_small o i _ hi]
  ring

theorem part_x (m : Model Y o) (g : J) : part (x Y) g = cornerSum Y - 42 := by
  have fixed : ∀ b : Bool, ∀ i : J, (T b * F * Eᵀ) i 0 = -42 := by decide +kernel
  have p : ∑ i, F g i * x Y i = -42 := by
    rw [← fixed o g,← m.quotient,Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply,x,tailSum]
    exact congrArg (fun t => F g i * t) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  simp only [part,B_F,add_mul,Finset.sum_add_distrib,p]
  change -42 + tailSum (x Y) = _
  rw [x_tail]
  ring

theorem total_x (m : Model Y o) : total (x Y) = 3 * cornerSum Y - 126 := by
  rw [combined,part_x m,part_x m,part_x m]
  ring

end Archive27.Contrast.Blocks
