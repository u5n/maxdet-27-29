import Catalogue29.PanelData
import Order29.Panel.Bound

/-!
# Three archival applications of the 27-row bound

The square determinant labels are checked by triangular multipliers.
The Gram entries in the indicated panel are also checked inside Lean.
-/
namespace Catalogue29.Panels
open Exact Exact.Quadratic Matrix

def ok (r : ℕ × ℕ × Input) : Bool :=
  decide (315*7^12 < r.2.1) && r.2.2.triangle 29 r.2.1 &&
    (List.range 27).all fun i => (List.range 27).all fun j =>
      decide (i = j ∨ r.2.2.rawAt i j = 1)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem checked : cases.all ok = true := by decide +kernel

def list : List (Sq 29) := cases.map (fun r => r.2.2.A 29)

theorem excludes {X : Sq 29} (s : Signs X) : gram X ∉ list := by
  intro mem
  obtain ⟨⟨id,k,t⟩,ht,e⟩ := List.mem_map.mp mem
  have b := List.all_eq_true.mp checked (id,k,t) ht
  simp only [ok,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at b
  have det := Input.det b.1.2
  rw [e,gram_det,cut] at det
  let T := Finset.Iio (⟨27,by decide⟩ : Fin 29)
  have pl : DoublePanel.Panel X T := by
    intro i hi j hj ne
    have u : i.val < 27 := (show i < (⟨27,by decide⟩ : Fin 29) from Finset.mem_Iio.mp hi)
    have v : j.val < 27 := (show j < (⟨27,by decide⟩ : Fin 29) from Finset.mem_Iio.mp hj)
    rw [← e]
    change |t.rawAt i j| = 1
    rw [(b.2 i u j v).resolve_left (fun z => ne (Fin.ext z)),abs_one]
  have cap := DoublePanel.bound s (show T.card = 27 from Fin.card_Iio _) pl
  have lt := cap.trans_lt (Nat.mul_lt_mul_of_pos_left b.1.1 (by decide : 0 < 2^28))
  have z := Nat.pow_lt_pow_left lt (show 2 ≠ 0 by decide)
  have y : (X.det.natAbs:ℤ)^2 < ((2^28*k:ℕ):ℤ)^2 := by exact_mod_cast z
  rw [Int.natCast_natAbs,sq_abs] at y
  exact (ne_of_lt y) det

end Catalogue29.Panels
