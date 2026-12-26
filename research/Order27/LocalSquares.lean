import Order27.BalanceFinal

/-! # Possible square values below order 511

The input is the actual balanced integer maximum, including the
unequal-size cases. Newton's integer square root is reduced in the kernel.
-/
namespace Order27.Balance

def fullMax (h : ℕ) := 4^(4*h+2) * maximum h

def squarePass (h : ℕ) :=
  decide ((fullMax h).sqrt^2 ≠ fullMax h ∨ h = 22 ∨ h = 36 ∨ h = 99)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem square_test : (List.range 126).all (fun r => squarePass (r+1)) = true := by
  decide +kernel

theorem square_orders {h y : ℕ} (hh : 0 < h) (small : 4*h+3 < 511)
    (eq : y^2 = fullMax h) : h = 22 ∨ h = 36 ∨ h = 99 := by
  have e := List.all_eq_true.mp square_test (h-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hh,squarePass,decide_eq_true_eq] at e
  exact e.resolve_left (by rw [← eq,Nat.sqrt_eq'];simp)

end Order27.Balance
