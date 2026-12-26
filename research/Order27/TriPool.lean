import Order27.TriColumns
import Order27.TriOrder

/-! # Every column of a sufficiently large triple reaches the second list -/
namespace Order27.Tri
open Forced (P M d)
variable {L : List ℕ} {table : List Label}
variable {V : Fin 3 → Fin L.sum → ℚ}

abbrev needed (L : List ℕ) := limit (P L) (M L)
abbrev mult (L : List ℕ) := d (P L) (M L)

theorem raw_test (h : audit table L = true) (a : ∀ i, Active L (V i))
    (big : needed L ≤ mult L * (col L (V 0)).val * (col L (V 1)).val * (col L (V 2)).val) :
    test table (P L) (M L) (best L) L (pool L) = true ∧
    (∀ i, (col L (V i)).val ≤ best L) ∧ (∀ i, col L (V i) ∈ pool L) := by
  let u := fun i => (col L (V i)).val
  obtain ⟨j,_,largest⟩ := Finset.univ.exists_max_image u Finset.univ_nonempty
  have mx (i) : u i ≤ u j := largest i (Finset.mem_univ _)
  have bound : needed L ≤ mult L * (u j)^3 := by
    rw [show mult L * (u j)^3 = mult L * u j * u j * u j by ring]
    exact big.trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (mx 0)) (mx 1)) (mx 2))
  have b := (a j).first bound
  have all (i) : u i ≤ best L := (mx i).trans b
  refine ⟨?_,all,?_⟩
  · have hi := bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a j).cap_zero _))
    have pos := ((a j).pos.trans_le b).ne'
    unfold audit at h
    dsimp only at h
    rw [ite_eq_right hi.not_gt,ite_eq_right pos] at h
    exact h
  · intro i
    apply (a i).next
    change needed L ≤ mult L * u i * (best L)^2
    change needed L ≤ mult L * u 0 * u 1 * u 2 at big
    fin_cases i
    · exact big.trans (by
        rw [sq,← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (all 1)) (all 2))
    · have le : needed L ≤ mult L * u 1 * u 0 * u 2 := by
        rw [Nat.mul_right_comm (mult L) (u 1)]
        exact big
      exact le.trans (by
        rw [sq,← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (all 0)) (all 2))
    · have le : needed L ≤ mult L * u 2 * u 0 * u 1 := by
        rw [Nat.mul_right_comm (mult L) (u 2),Nat.mul_right_comm _ (u 2)]
        exact big
      exact le.trans (by
        rw [sq,← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (all 0)) (all 1))

noncomputable def orderPerm (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![i,j,k] (Finite.injective_iff_bijective.mp (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (a h).elim
    · exact (b h).elim
    · exact (a h.symm).elim
    · rfl
    · exact (c h).elim
    · exact (b h.symm).elim
    · exact (c h.symm).elim
    · rfl))

theorem order_exists (h : ∀ i, col L (V i) ∈ pool L) :
    ∃ e : Equiv.Perm (Fin 3), Ordered (pool L) (col L (V (e 0)))
      (col L (V (e 1))) (col L (V (e 2))) := by
  rcases arrange (h 0) (h 1) (h 2) with m|m|m|m|m|m
  · exact ⟨orderPerm 0 1 2 (by decide) (by decide) (by decide),m⟩
  · exact ⟨orderPerm 0 2 1 (by decide) (by decide) (by decide),m⟩
  · exact ⟨orderPerm 1 0 2 (by decide) (by decide) (by decide),m⟩
  · exact ⟨orderPerm 1 2 0 (by decide) (by decide) (by decide),m⟩
  · exact ⟨orderPerm 2 0 1 (by decide) (by decide) (by decide),m⟩
  · exact ⟨orderPerm 2 1 0 (by decide) (by decide) (by decide),m⟩

end Order27.Tri
