import Panel26.Basic

/-!
# Completion data for a constant column on 25 near-orthogonal rows
-/
namespace Panel25
open Exact Matrix Panel26

structure Full (X : Sq 29) (T : SetN 29) (j : I) : Prop where
  signs : Signs X
  size : T.card = 25
  plain : Flat.Plain (gram X) T 1
  column : ∀ i ∈ T, X i j = 1

structure Finish (X : Sq 29) (T : SetN 29) (j : I) (p q r : Row) : Prop where
  sp : ∀ i, i ≠ j → PM (p i)
  sq : ∀ i, i ≠ j → PM (q i)
  sr : ∀ i, i ≠ j → PM (r i)
  zp : p j = 0
  zq : q j = 0
  zr : r j = 0
  xp : ∀ i ∈ T, X i ⬝ᵥ p = 0
  xq : ∀ i ∈ T, X i ⬝ᵥ q = 0
  xr : ∀ i ∈ T, X i ⬝ᵥ r = 0
  pp : p ⬝ᵥ p = 28
  qq : q ⬝ᵥ q = 28
  rr : r ⬝ᵥ r = 28
  pq : p ⬝ᵥ q = 0
  pr : p ⬝ᵥ r = 0
  qr : q ⬝ᵥ r = 0

end Panel25
