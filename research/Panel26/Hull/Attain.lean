import Order29.Panel.Bound

/-!
# A sharp witness for the restricted determinant bound

The construction in attain.py builds this matrix from an order-28
Paley matrix. Here the verification depends only on its explicit signs
and on a triangular multiplier checked by Exact.check.
-/
namespace Panel26.Hull.Attain

open Exact Matrix

private def bits : Bits := [212104494, 116270544, 196432084, 512913142, 520935416, 509721054, 220378773, 206863297, 210357589, 518856357, 172810423, 111272681, 119802743, 531560515, 176821199, 110402715, 519488285, 174218361, 197439052, 205424876, 130210212, 233327258, 101677596, 170381186, 214405746, 108582470, 179878704, 503316480, 257631531]
private def mult : Coeff := [
  [1],
  [-1, 1],
  [0, -1, 1],
  [-1, 0, 0, 1],
  [-1, -1, 0, 1, 1],
  [0, -1, 0, 1, 1, -1],
  [-1, -1, 1, 0, 0, 0, -1],
  [-2, -1, 2, -1, -1, -1, -2, -2],
  [-4, -3, 4, -1, -1, -1, -2, -2, -2],
  [5, -5, 2, 3, 3, -4, 6, 6, -1, -7],
  [10, -10, 11, -1, 6, -8, 5, 12, -2, -14, 7],
  [-4, 0, -1, -1, 0, 2, -3, -2, 0, 4, -1, -2],
  [2, -10, 2, 4, 6, -4, -1, 8, 5, -6, 5, -4, -7],
  [4, -25, 3, 15, 8, -13, -5, 23, 16, -21, 14, -7, -21, -7],
  [1, -14, 2, 8, 5, -8, -4, 12, 9, -11, 8, -5, -12, -4, 1],
  [-23, -5, -19, -4, 17, 10, -1, -15, 6, 7, 14, -14, -21, 14, 7, -21],
  [1, 6, -1, 2, 2, 2, -3, -3, -3, 7, 0, 0, 0, 7, 0, 0, 7],
  [3, 1, 2, 0, 0, 0, 0, 0, 0, 1, -2, 3, 3, 1, -2, 3, 1, -2],
  [-14, -18, -5, -8, -1, -8, 5, 12, 5, -22, 16, -17, -10, -22, 9, -10, -22, 9, 7],
  [-5, 0, -2, -2, 2, 1, -4, 0, -1, 2, 7, -5, -4, -1, 3, -4, -1, 3, 4, -3],
  [-1, 2, 0, 0, 0, 1, -2, -2, -1, 2, 1, 1, 0, 1, 1, 0, 1, 1, 2, -3, 2],
  [2, 0, 0, 0, 0, 0, 2, 0, 1, 0, -2, 1, 1, 1, -1, 0, 0, -1, -2, 2, -1, 1],
  [-1, 0, 0, 0, 0, 1, -1, 0, -1, 1, 1, -1, -1, 0, 0, -1, 1, 1, 1, -1, 0, 0, -1],
  [0, 1, 0, 1, 0, 0, -1, -1, 0, 1, -1, 1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, -1],
  [-2, 0, 1, 0, 1, 0, -1, -2, -2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, -2, 1, -1, 0, 0, -2],
  [1, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1, 0, 1, -1, 0, 1, -1],
  [0, 1, 0, -1, -1, -1, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, -1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, -1],
  [-13, -13, -34, 25, 25, 25, -20, -20, -20, 25, -13, -20, -20, 25, -13, -20, 25, -13, -20, -20, -20, -20, -20, -20, -20, -20, -20, 32, -49]]

def X : Sq 29 := matrix 29 bits

def T : SetN 29 := ({28} : SetN 29)ᶜ

def S : SetN 29 := ({16,20,24} : SetN 29)ᶜ

theorem signs : Signs X := isSign _ _

set_option maxHeartbeats 16000000 in
theorem value : X.det.natAbs = 2^28 * (315*7^12) :=
  check 29 mult bits _ (by decide +kernel)

theorem size : T.card = 28 ∧ S.card = 26 := by
  simp only [T,S,Finset.card_compl,Fintype.card_fin]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem rows : DoublePanel.Panel X T := by
  unfold DoublePanel.Panel
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem columns : DoublePanel.Panel Xᵀ S := by
  unfold DoublePanel.Panel
  decide +kernel

#print axioms value
#print axioms rows
#print axioms columns

end Panel26.Hull.Attain
