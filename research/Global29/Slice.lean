import Global29.Check

/-!
# Streaming check between two layers

A record with no rejection certificate links to the next remaining entry.
The count to be consumed and the two current indices are explicit.
-/
namespace Global29
open Upper29.Cover

def slice (src dst : Layer) (r : Nat) : Nat → Nat → Nat → List (Option Cert) → Bool
  | _, _, 0, [] => true
  | i, j, n+1, (some v)::rest => v.check src r i && slice src dst r (i+1) j n rest
  | i, j, n+1, none::rest =>
    decide (j < dst.size) && (src.get i == dst.get j) && slice src dst r (i+1) (j+1) n rest
  | _, _, _, _ => false

end Global29
