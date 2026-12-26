import Order27.BalancePeriod
import Order27.BalanceFinite
import Order27.BalanceMaximum

/-! # The exact maximizing shapes at all orders 4h+3 with h positive -/
namespace Order27.Balance
open Exact.Blocks
variable {h k : ℕ} {L : List ℕ}

theorem orders (hh : 0 < h) (hk : 0 < k) (le : k ≤ 7) :
    (Wins h k → valueAt h k = valueAt h (count h)) ∧
    (¬ Wins h k → valueAt h k < valueAt h (count h)) := by
  by_cases small : h ≤ 14
  · exact small_orders hh small hk le
  have t : count h = 7 := by simp [count,small,show ¬ h ≤ 2 by omega]
  constructor
  · rintro (rfl|⟨rfl,_⟩)
    · rfl
    · omega
  · intro ne
    have lt : k < 7 := lt_of_le_of_ne le (fun e => ne (.inl (e.trans t.symm)))
    rw [t]
    exact seven_wins hk lt (by omega)

def winner (h : ℕ) := shape (4*h+3) (count h)

theorem winner_fits (hh : 0 < h) : fits (4*h+3) (winner h) = true :=
  shape_fits (count_bounds hh).1 (count_bounds hh).2.2

theorem winner_sum (hh : 0 < h) : (winner h).sum = 4*h+3 :=
  shape_sum _ (count_bounds hh).1

theorem winning_value (hh : 0 < h) (w : Wins h k) :
    index h (shape (4*h+3) k) = index h (winner h) :=
  (orders hh (wins_bounds hh w).1 (wins_bounds hh w).2.1).1 w

theorem Top.unique (p : Top h L) (hh : 0 < h) (v : fits (4*h+3) L = true)
    (s : L.sum = 4*h+3) :
    Wins h L.length ∧ L = shape (4*h+3) L.length := by
  have pos := fits_positive v
  have le := p.seven hh pos s
  have ne : L ≠ [] := by rintro rfl; simp at s
  have hk : 0 < L.length := List.length_pos_iff.mpr ne
  have eq := sorted_canonical v (p.balanced hh pos s) ne
  rw [s] at eq
  refine ⟨?_,eq⟩
  by_contra bad
  have gt := (orders hh hk le).2 bad
  have t := p (winner h) ((winner_sum hh).trans s.symm)
  exact gt.not_ge (t.trans_eq (congrArg (index h) eq))

theorem top_winner (hh : 0 < h) : Top h (winner h) := by
  obtain ⟨L,v,s,p⟩ := top_exists hh
  obtain ⟨w,e⟩ := p.unique hh v s
  have eq := (congrArg (index h) e).trans (winning_value hh w)
  intro R r
  exact (p R (r.trans ((winner_sum hh).trans s.symm))).trans_eq eq

theorem maximum_iff (hh : 0 < h) (v : fits (4*h+3) L = true) (s : L.sum = 4*h+3) :
    Top h L ↔ Wins h L.length ∧ L = shape (4*h+3) L.length := by
  refine ⟨fun p => p.unique hh v s,?_⟩
  rintro ⟨w,e⟩ R r
  have cmp := top_winner hh R (r.trans (s.trans (winner_sum hh).symm))
  exact cmp.trans_eq ((congrArg (index h) e).trans (winning_value hh w)).symm

end Order27.Balance
