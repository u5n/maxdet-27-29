import Order27.ExtensionScan

/-! # Sharp nonclustered one-point threshold -/
namespace Order27.Extensions
open Exact.Blocks

def critical : ℕ := 41723763250933876654080
def punctured : List ℕ := [5,5,5,4,4,3]
def incident : List ℕ := [0,0,0,0,0,2]

def crown : Test := fun _ _ L ts _ _ =>
  simple L ts || (decide (L = punctured) && decide (ts = incident))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 180000000 in
theorem scan_crown : survey critical crown 53 26 26 1 0 [] = true := by decide +kernel

theorem crown_only {L ts : List ℕ} (valid : fits 26 L = true) (total : L.sum = 26)
    (ct : Counts L ts) (big : large critical L ts) :
    simple L ts = true ∨ L = punctured ∧ ts = incident := by
  simpa only [crown,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    using survey26 scan_crown valid total ct big

end Order27.Extensions
