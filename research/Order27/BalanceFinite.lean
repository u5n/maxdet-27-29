import Order27.BalanceShape

/-! # Exact finite comparisons for orders 7 through 59
The exceptional value h = 2 is a genuine tie between five and six parts.
-/
namespace Order27.Balance

def count (h : ℕ) := if h ≤ 2 then 5 else if h ≤ 14 then 6 else 7
def Wins (h k : ℕ) := k = count h ∨ h = 2 ∧ k = 6
def valueAt (h k : ℕ) := index h (shape (4*h+3) k)

def trial (h k : ℕ) :=
  if k = count h ∨ h = 2 ∧ k = 6 then decide (valueAt h k = valueAt h (count h))
  else decide (valueAt h k < valueAt h (count h))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem first_orders : (List.range 14).all (fun i =>
    (List.range 7).all (fun j => trial (i+1) (j+1))) = true := by
  decide +kernel

variable {h k : ℕ}

theorem count_bounds (hh : 0 < h) :
    0 < count h ∧ count h ≤ 7 ∧ count h ≤ 4*h+3 := by
  unfold count
  split_ifs <;> omega

theorem wins_bounds (hh : 0 < h) (w : Wins h k) :
    0 < k ∧ k ≤ 7 ∧ k ≤ 4*h+3 := by
  rcases w with rfl|⟨rfl,rfl⟩
  · exact count_bounds hh
  · decide

theorem small_orders (hh : 0 < h) (small : h ≤ 14) (hk : 0 < k) (le : k ≤ 7) :
    (Wins h k → valueAt h k = valueAt h (count h)) ∧
    (¬ Wins h k → valueAt h k < valueAt h (count h)) := by
  have u := List.all_eq_true.mp first_orders (h-1) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u (k-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hh,Nat.sub_add_cancel hk,trial] at v
  constructor
  · intro w
    unfold Wins at w
    rw [ite_eq_left w] at v
    exact of_decide_eq_true v
  · intro w
    unfold Wins at w
    rw [ite_eq_right w] at v
    exact of_decide_eq_true v

end Order27.Balance
