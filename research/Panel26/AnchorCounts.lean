import Panel26.AnchorAlgebra
import Mathlib.Data.Finset.Max

/-!
# Even and odd coordinates for the integral panel test

E counts even half-sums and N counts odd half-sums of absolute value
one or three. A row of B has an odd entry at every coordinate of the
same parity. Every nonzero entry at an opposite parity coordinate costs
at least four units in its sum of squares.
-/

namespace Panel26.Anchor
open Exact Finset

def ev (x : ℤ) : ℤ := if 2 ∣ x then 1 else 0
def od (x : ℤ) : ℤ := 1 - ev x
def tiny (x : ℤ) : ℤ := if |x| = 1 ∨ |x| = 3 then 1 else 0

def E (v : Row) := ∑ i, ev (v i)
def O (v : Row) := ∑ i, od (v i)
def N (v : Row) := ∑ i, tiny (v i)

/-- Minimum possible square of an odd half-sum at the indicated even count. -/
def minimumOdd (e : ℤ) := if e ≤ 2 then 25 else if e ≤ 10 then 9 else 1

theorem eo (v : Row) : E v + O v = 29 := by
  rw [E,O,← Finset.sum_add_distrib]
  simp [od,I]

theorem E_nonneg (v : Row) : 0 ≤ E v := by
  apply Finset.sum_nonneg
  intro i _
  unfold ev
  split <;> decide

theorem N_nonneg (v : Row) : 0 ≤ N v := by
  apply Finset.sum_nonneg
  intro i _
  unfold tiny
  split <;> decide

theorem N_le (v : Row) : N v ≤ O v := by
  apply Finset.sum_le_sum
  intro i _
  have e : 2 ∣ |v i| ↔ 2 ∣ v i := dvd_abs _ _
  unfold tiny od ev
  split_ifs <;> omega

private theorem residue (x : ℤ) : 4 ∣ x^2 - od x := by
  unfold od ev
  split
  · rename_i h
    obtain ⟨a,e⟩ := h
    exact ⟨a*a,by rw [e];ring⟩
  · rename_i h
    have e : x = 2*(x/2)+1 := by omega
    exact ⟨(x/2)*(x/2)+x/2,by nlinarith only [congrArg (fun z : ℤ => z^2) e]⟩

theorem square_lower {x k : ℤ} (p : 0 ≤ k) (h : k ≤ |x|) : k^2 ≤ x^2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ p h 2

theorem even_values {x : ℤ} (hx : 2 ∣ x) :
    x^2 = 0 ∨ x^2 = 4 ∨ x^2 = 16 ∨ 36 ≤ x^2 := by
  have e : 2 ∣ |x| := (dvd_abs _ _).mpr hx
  have nn := abs_nonneg x
  have q : |x| = 0 ∨ |x| = 2 ∨ |x| = 4 ∨ 6 ≤ |x| := by omega
  rcases q with u|u|u|u
  · exact .inl (by rw [← sq_abs x,u];decide)
  · exact .inr (.inl (by rw [← sq_abs x,u];decide))
  · exact .inr (.inr (.inl (by rw [← sq_abs x,u];decide)))
  · exact .inr (.inr (.inr (square_lower (by decide) u)))

theorem odd_values {x : ℤ} (hx : ¬ 2 ∣ x) :
    (|x| = 1 ∧ x^2 = 1) ∨ (|x| = 3 ∧ x^2 = 9) ∨ x^2 = 25 ∨ 49 ≤ x^2 := by
  have e : ¬ 2 ∣ |x| := fun t => hx ((dvd_abs _ _).mp t)
  have nn := abs_nonneg x
  have q : |x| = 1 ∨ |x| = 3 ∨ |x| = 5 ∨ 7 ≤ |x| := by omega
  rcases q with u|u|u|u
  · exact .inl ⟨u,by rw [← sq_abs x,u];decide⟩
  · exact .inr (.inl ⟨u,by rw [← sq_abs x,u];decide⟩)
  · exact .inr (.inr (.inl (by rw [← sq_abs x,u];decide)))
  · exact .inr (.inr (.inr (square_lower (by decide) u)))

variable {X : Sq 29} {T : SetN 29}

theorem Data.mod4 (h : Data X T) : 4 ∣ 351 - O (b X T) := by
  have e : 4 ∣ ∑ i, ((b X T i)^2 - od (b X T i)) :=
    Finset.dvd_sum (fun i _ => residue _)
  rw [Finset.sum_sub_distrib,h.mass] at e
  exact e

theorem Data.odd_bound (h : Data X T) (i : I) (hi : ¬2 ∣ b X T i) :
    O (b X T) ≤ 14 + b X T i ^ 2 := by
  rw [← h.norm]
  apply Finset.sum_le_sum
  intro j _
  unfold od ev
  split
  · simpa using sq_nonneg (B X T i j)
  · rename_i hj
    have p := h.parity i j
    have q := odd_values (show ¬2 ∣ B X T i j by omega)
    omega

theorem Data.even_bound (h : Data X T) (i : I) (hi : 2 ∣ b X T i) :
    E (b X T) ≤ 14 + b X T i ^ 2 := by
  rw [← h.norm]
  apply Finset.sum_le_sum
  intro j _
  unfold ev
  split
  · rename_i hj
    have p := h.parity i j
    have q := odd_values (show ¬2 ∣ B X T i j by omega)
    omega
  · exact sq_nonneg _

theorem Data.choose_even (h : Data X T) :
    ∃ i : I, 2 ∣ b X T i ∧ ∀ j : I, 2 ∣ b X T j → b X T i ^ 2 ≤ b X T j ^ 2 := by
  let t := Finset.univ.filter (fun i => 2 ∣ b X T i)
  have nonempty : t.Nonempty := by
    by_contra! a
    have z : E (b X T) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have k : i ∉ t := by rw [a];simp
      simp only [t,Finset.mem_filter,Finset.mem_univ,true_and] at k
      exact ite_eq_right k
    have e := eo (b X T)
    have q := h.mod4
    omega
  obtain ⟨i,hi,e⟩ := Finset.exists_min_image t (fun j => b X T j ^ 2) nonempty
  exact ⟨i,(Finset.mem_filter.mp hi).2,
    fun j hj => e j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

end Panel26.Anchor
