import Global29.MatchFrame
import Cover.Encoding
import Cover.Fit27

/-!
# Unconditional exclusion of the matching in the 27-point layer

This is a restriction on the first 27 rows alone. An ordered submatrix
with twelve disjoint off-diagonal entries −3 (and their transposes), the
other off-diagonal entries +1, cannot be the Gram of 27 rows of a sign
matrix of width 29, even without any determinant threshold.
-/
namespace Global29.Matching
open Upper29 Upper29.Cover Exact

def matching : Raw := ⟨[[],[],[],
  [(4,-1)],[(3,-1)],[(6,-1)],[(5,-1)],[(8,-1)],[(7,-1)],
  [(10,-1)],[(9,-1)],[(12,-1)],[(11,-1)],[(14,-1)],[(13,-1)],
  [(16,-1)],[(15,-1)],[(18,-1)],[(17,-1)],[(20,-1)],[(19,-1)],
  [(22,-1)],[(21,-1)],[(24,-1)],[(23,-1)],[(26,-1)],[(25,-1)]]⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem transform : Compatible (matching.mat 27) := by
  unfold Compatible
  decide +kernel

variable {X : Sq 29} {w : Fin 27 → Fin 29} {R : Set29} {d : ℕ}

theorem no_rows (sx : Signs X) (g : ∀ i k, gram X (w i) (w k) = matching.mat 27 i k) :
    False := excluded sx g transform

set_option maxRecDepth 10000 in
theorem reject44 (sx : Signs X) (c : Candidate (gram X) d)
    (place : Presented (gram X) R (fit27.get 44) w) : False := by
  have p : Place (gram X) R (matching.mat 27) w :=
    place.place c (by decide +kernel) (by decide +kernel)
  exact no_rows sx p.cell

#check no_rows
#print axioms no_rows
#check reject44
#print axioms reject44
end Global29.Matching
