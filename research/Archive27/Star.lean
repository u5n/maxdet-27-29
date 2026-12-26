import Archive27.Blocks

/-!
# A putative three-edge star supplies four special rows
-/

namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq Signs gram)

structure Star (Y : Sq 27) (o : Bool) (r : I) : Prop where
  model : Model Y o
  last : 21 ≤ r.val
  centre : colDefects Yᵀ r = 3

def dot (u v : V) := ∑ i, u i * v i
def H (Y : Sq 27) (r i : I) := tailSum (fun j => Y i j * Y r j)

variable {Y : Sq 27} {o : Bool} {r : I}

theorem Star.zero (s : Star Y o r) : x Y r = 0 := by
  have a := x_count s.model.signs r s.last
  rw [s.centre] at a
  omega

theorem Star.corner (s : Star Y o r) : cornerSum Y = 30 := by
  have a := s.model.transpose.three_star r s.centre
  rw [defects_transpose] at a
  have e := corner_count s.model.signs
  omega

theorem Star.negative (s : Star Y o r) (j : I) (hj : j.val < 21) : Y r j = -1 := by
  have n (k : I) : 0 ≤ big k * Y r k + big k := by
    rcases s.model.signs r k with a|a <;> unfold big small <;> split <;> rw [a] <;> decide
  have z : ∑ k, (big k * Y r k + big k) = 0 := by
    rw [Finset.sum_add_distrib,← total,total_small s.model _ s.last,s.zero,big_sum]
    decide
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n k)).mp z j (Finset.mem_univ _)
  rw [big,small,ite_eq_right (not_le.mpr hj)] at e
  omega

theorem Star.mixed (s : Star Y o r) (i : I) (hi : i.val < 21) :
    H Y r i = 6 + 3 * x Y i := by
  have a := s.last
  have e : dot (Y i) (Y r) = -1 := by
    rw [dot,← Exact.gram_entry,s.model.rows,winner,Matrix.of_apply,
      ite_eq_right (show i ≠ r by intro e;rw [e] at hi;omega),ite_eq_right (show i.val/7 ≠ r.val/7 by omega)]
  have w : total (fun j => Y i j * Y r j) = -total (Y i) := by
    rw [total,total,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j.val < 21
    · rw [s.negative j h];ring
    · simp [big,small,not_lt.mp h]
  rw [dot,all (fun j => Y i j * Y r j),w,total_big s.model _ hi,← H] at e
  omega

theorem Star.range (s : Star Y o r) (i : I) (hi : i.val < 21) :
    x Y i = 0 ∨ x Y i = -2 := by
  have n : 0 ≤ ∑ j, small j * (Y i j * Y r j + Y i j + Y r j + 1) := by
    apply Finset.sum_nonneg
    intro j _
    rcases s.model.signs i j with a|a <;> rcases s.model.signs r j with b|b <;>
      unfold small <;> split <;> rw [a,b] <;> decide
  simp only [mul_add,mul_one,Finset.sum_add_distrib,small_sum] at n
  change 0 ≤ H Y r i + x Y i + x Y r + 6 at n
  have e := s.mixed i hi
  obtain ⟨g,hg⟩ := exists_B hi
  have b := part_bound s.model.signs i g
  rw [part_row s.model,action_big _ _ _ _ hg,T_diag] at b
  have z := s.zero
  have t := x_even s.model.signs i
  omega

theorem Star.distinguished (s : Star Y o r) (g : J) :
    ∃ i : I, i.val / 7 = g.val ∧ x Y i = 0 := by
  by_contra! h
  have e : part (x Y) g = ∑ i, B g i * (-2) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases d : i.val / 7 = g.val
    · rw [(s.range i (B_lt d)).resolve_left (h i d)]
    · simp [B,d]
  rw [part_x s.model,s.corner,← Finset.sum_mul,B_sum] at e
  omega

theorem Star.copy (s : Star Y o r) (i : I) (hi : i.val < 21) (e : x Y i = 0)
    (j : I) (hj : 21 ≤ j.val) : Y i j = Y r j := by
  have n (k : I) : 0 ≤ small k - small k * (Y i k * Y r k) := by
    rcases s.model.signs i k with a|a <;> rcases s.model.signs r k with b|b <;>
      unfold small <;> split <;> rw [a,b] <;> decide
  have z : ∑ k, (small k - small k * (Y i k * Y r k)) = 0 := by
    rw [Finset.sum_sub_distrib,small_sum,← tailSum,← H,s.mixed i hi,e]
    decide
  have q := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => n k)).mp z j (Finset.mem_univ _)
  rw [small,ite_eq_left hj] at q
  rcases s.model.signs i j with a|a <;> rcases s.model.signs r j with b|b <;>
    rw [a,b] at q ⊢ <;> omega

structure Leaders (Y : Sq 27) (a : J → I) : Prop where
  place : ∀ g, (a g).val / 7 = g.val
  zero : ∀ g, x Y (a g) = 0

theorem Star.leaders (s : Star Y o r) : ∃ a : J → I, Leaders Y a := by
  choose a p q using s.distinguished
  exact ⟨a,p,q⟩

end Archive27.Contrast.Blocks
