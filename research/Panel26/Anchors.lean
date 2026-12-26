import Panel26.AnchorCounts

/-!
# An even and an odd anchor for every 26-row panel

Take a coordinate of least squared half-sum among the even ones.
If its row has no zero amongst the small odd coordinates, the two mass
inequalities leave just E = 18, N = 0 and minimum even square 4.
That case would have to distribute an excess of 4 over a baseline of 347.
Every positive increment is at least 12.
-/

namespace Panel26.Anchor
open Exact Finset

variable {X : Sq 29} {T : SetN 29}

private theorem small_even {x : ℤ} (p : 2 ∣ x) (h : x^2 ≤ 16) :
    |x| = 0 ∨ |x| = 2 ∨ |x| = 4 := by
  have e : 2 ∣ |x| := (dvd_abs _ _).mpr p
  have nn := abs_nonneg x
  by_contra! t
  have f := square_lower (by decide : (0:ℤ) ≤ 6) (show (6:ℤ) ≤ |x| by omega)
  omega

private theorem lower (h : Data X T) {m : ℤ}
    (smallest : ∀ j : I, 2 ∣ b X T j → m ≤ b X T j ^ 2) :
    m * E (b X T) + 25 * O (b X T) -
      (25 - minimumOdd (E (b X T))) * N (b X T) ≤ 351 := by
  let v := b X T
  let a := minimumOdd (E v)
  have level (j : I) (hj : ¬2 ∣ v j) : a ≤ v j ^ 2 := by
    have e := eo v
    have z : O v ≤ 14 + v j ^ 2 := h.odd_bound j hj
    have t := odd_values hj
    unfold a minimumOdd
    split_ifs <;> omega
  have point (j : I) : m * ev (v j) + 25 * od (v j) - (25-a) * tiny (v j) ≤ v j ^ 2 := by
    by_cases e : 2 ∣ v j
    · have f : 2 ∣ |v j| := (dvd_abs _ _).mpr e
      have g : ¬(|v j| = 1 ∨ |v j| = 3) := by omega
      simpa [ev,od,tiny,e,g] using (show m ≤ v j ^ 2 from smallest j e)
    · by_cases l : |v j| = 1 ∨ |v j| = 3
      · simpa [ev,od,tiny,e,l] using level j e
      · have z : 25 ≤ v j ^ 2 := by have := odd_values e;omega
        simpa [ev,od,tiny,e,l] using z
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => point j)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,show ∑ j, v j ^ 2 = 351 from h.mass] at t
  exact t

private theorem extra_cost (h : Data X T) (i : I) (hi : 2 ∣ b X T i)
    (none : ∀ j, tiny (b X T j) = 1 → B X T i j ≠ 0) :
    E (b X T) + 4 * N (b X T) ≤ 14 + b X T i ^ 2 := by
  rw [E,N,Finset.mul_sum,← Finset.sum_add_distrib,← h.norm]
  apply Finset.sum_le_sum
  intro j _
  have p := h.parity i j
  by_cases e : 2 ∣ b X T j
  · have f : 2 ∣ |b X T j| := (dvd_abs _ _).mpr e
    have g : ¬(|b X T j| = 1 ∨ |b X T j| = 3) := by omega
    have z := odd_values (show ¬2 ∣ B X T i j by omega)
    rw [ev,tiny,ite_eq_left e,ite_eq_right g]
    omega
  · rw [ev,ite_eq_right e]
    by_cases y : |b X T j| = 1 ∨ |b X T j| = 3
    · have z : tiny (b X T j) = 1 := ite_eq_left y
      have l := even_values (show 2 ∣ B X T i j by omega)
      have q : B X T i j ^ 2 ≠ 0 := pow_ne_zero _ (none j z)
      rw [z]
      omega
    · rw [tiny,ite_eq_right y,mul_zero,zero_add]
      exact sq_nonneg _

set_option maxHeartbeats 2000000 in
private theorem narrow (e o n m : ℤ) (sum : e + o = 29)
    (pe : 0 ≤ e) (pn : 0 ≤ n) (no : n ≤ o) (res : 4 ∣ 351 - o)
    (levels : m=0 ∨ m=4 ∨ m=16 ∨ 36 ≤ m) (row : e ≤ 14 + m)
    (budget : m*e + 25*o - (25-minimumOdd e)*n ≤ 351)
    (cross : m ≤ 16 → e + 4*n ≤ 14+m) :
    e=18 ∧ n=0 ∧ m=4 := by
  have : e=2 ∨ e=6 ∨ e=10 ∨ e=14 ∨ e=18 ∨ e=22 ∨ e=26 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [minimumOdd] at budget <;> omega

private theorem impossible (h : Data X T) (e : E (b X T) = 18) (n : N (b X T) = 0)
    (minimum : ∀ j, 2 ∣ b X T j → 4 ≤ b X T j ^ 2) : False := by
  let v := b X T
  have zero (j : I) : tiny (v j) = 0 := by
    have pos (k : I) (_ : k ∈ Finset.univ) : 0 ≤ tiny (v k) := by
      unfold tiny
      split <;> decide
    exact (Finset.sum_eq_zero_iff_of_nonneg pos).mp n j (Finset.mem_univ _)
  let gap (j : I) := v j ^ 2 - 4*ev (v j) - 25*od (v j)
  have d (j : I) : gap j = 0 ∨ 12 ≤ gap j := by
    by_cases a : 2 ∣ v j
    · have q : 4 ≤ v j ^ 2 := minimum j a
      have z := even_values a
      simp only [gap,od,ev,ite_eq_left a]
      omega
    · have z := odd_values a
      have l : ¬(|v j| = 1 ∨ |v j| = 3) := by
        intro t
        have p : tiny (v j) = 1 := ite_eq_left t
        exact zero_ne_one ((zero j).symm.trans p)
      simp only [gap,od,ev,ite_eq_right a]
      omega
  have total : ∑ j, gap j = 4 := by
    have o : O (b X T) = 11 := by have := eo (b X T);omega
    simp only [gap,v,Finset.sum_sub_distrib,← Finset.mul_sum,h.mass]
    change 351 - 4 * E (b X T) - 25 * O (b X T) = 4
    omega
  have allzero (j : I) (_ : j ∈ Finset.univ) : gap j = 0 := by
    have pos (k : I) (_ : k ∈ Finset.univ) : 0 ≤ gap k := by have := d k;omega
    have p := Finset.single_le_sum pos (Finset.mem_univ j)
    have q := d j
    omega
  rw [Finset.sum_eq_zero allzero] at total
  omega

theorem Data.anchors (h : Data X T) :
    ∃ i j : I, B X T i j = 0 ∧
      (|b X T i| = 0 ∨ |b X T i| = 2 ∨ |b X T i| = 4) ∧
      (|b X T j| = 1 ∨ |b X T j| = 3) := by
  obtain ⟨i,hi,smallest⟩ := h.choose_even
  by_contra bad
  have cross (m : b X T i ^ 2 ≤ 16) : E (b X T) + 4*N (b X T) ≤ 14 + b X T i ^ 2 := by
    apply extra_cost h i hi
    intro j hj z
    have t : |b X T j| = 1 ∨ |b X T j| = 3 := by
      by_contra q
      rw [tiny,ite_eq_right q] at hj
      contradiction
    exact bad ⟨i,j,z,small_even hi m,t⟩
  obtain ⟨e,n,m⟩ := narrow _ _ _ _ (eo _) (E_nonneg _) (N_nonneg _) (N_le _) h.mod4
    (even_values hi) (h.even_bound i hi) (lower h smallest) cross
  rw [m] at smallest
  exact impossible h e n smallest

#print axioms Data.anchors

end Panel26.Anchor
