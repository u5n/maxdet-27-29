import Order29.Panel.Bound

/-!
# A common 25-element panel in the supplied order-29 witness

The same index set works on both sides. No global optimality result
for this witness is used.
-/
namespace Panel26.Example
open Exact Matrix

def X : Sq 29 := matrix 29 rows29

def T : SetN 29 := ({3,4,5,6} : SetN 29)ᶜ

theorem signs : Signs X := isSign _ _

set_option maxHeartbeats 3200000 in
theorem value : X.det.natAbs = 1188957517256767569920 := by
  exact Exact.check 29 left29 rows29 _ (by decide +kernel)

theorem size : T.card = 25 := by
  rw [T,Finset.card_compl,Fintype.card_fin]
  decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 12000 in
theorem rows : DoublePanel.Panel X T := by
  unfold DoublePanel.Panel
  decide +kernel

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 12000 in
theorem columns : DoublePanel.Panel Xᵀ T := by
  unfold DoublePanel.Panel
  decide +kernel

#print axioms value
#print axioms rows
#print axioms columns
end Panel26.Example
