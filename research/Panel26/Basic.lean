import Closure.Panel

/-!
# A basis adapted to a column constant on a 26-row panel
-/

namespace Panel26

open Exact Matrix

abbrev I := Fin 29
abbrev Row := I → ℤ

structure FullFrame (X : Sq 29) (T : SetN 29) (j : I) (p q r : Row) : Prop where
  zero_p : p j = 0
  zero_q : q j = 0
  partition : ∀ i, i ≠ j → (PM (p i) ∧ q i = 0) ∨ (p i = 0 ∧ PM (q i))
  ker_p : ∀ i ∈ T, X i ⬝ᵥ p = 0
  ker_q : ∀ i ∈ T, X i ⬝ᵥ q = 0
  ker_r : ∀ i ∈ T, X i ⬝ᵥ r = 0
  pp : p ⬝ᵥ p = 14
  qq : q ⬝ᵥ q = 14
  rr : r ⬝ᵥ r = 1512
  pq : p ⬝ᵥ q = 0
  pr : p ⬝ᵥ r = 0
  qr : q ⬝ᵥ r = 0
  special : r j = -28

end Panel26
