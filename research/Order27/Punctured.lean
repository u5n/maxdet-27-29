import Order27.ExtensionCensus
import Order27.ExtensionDet
import Order27.Compatible
import Order27.Orbit

/-! # The extremal nonclustered one-point extension

Start with blocks of lengths 5,5,5,4,4,3. The new vertex is joined to
the last two members of the final block. In the resulting partition
5,5,5,4,4,4 this deletes exactly one three-edge from one four-clique.
-/
namespace Order27.Extensions
open Matrix Exact.Blocks

def special : Fin punctured.sum → ℚ := fun i => if 24 ≤ i.val then 3 else -1
def defect := face (model 6 punctured) special 27
def cutoff : ℚ := (4:ℚ)^26 * critical

theorem special_letters : Ordinary special := by
  intro i
  unfold special
  split
  · exact .inr rfl
  · exact .inl rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem special_digits : digits punctured special = incident := by decide +kernel

theorem cutoff_pos : 0 < cutoff := by norm_num [cutoff,critical]

theorem defect_det : defect.det = cutoff := by
  have eq := det_formula (cap:=26) (by decide) (by decide) special_letters
  dsimp only at eq
  rw [special_digits] at eq
  norm_num [punctured,incident,prodPart,partSum,energy,occupancy,cost,load,mass,
    factor,signed] at eq
  norm_num [defect,cutoff,critical]
  linarith only [eq]

theorem defect_relax : Relax 27 defect := by
  have r := (realization (h:=6) (cap:=26) (L:=punctured)
    (by decide) (by decide) (by decide)).1
  change Relax 27 (model 6 punctured) at r
  have pos := defect_det.symm ▸ cutoff_pos
  rw [defect,face_det r.pd] at pos
  apply relax_face r _ ((face_pd r.pd _ _).mpr (pos_of_mul_pos_right pos r.pd.det_pos.le))
  intro i
  rcases special_letters i with e|e
  · rw [e]; exact minus_one
  · rw [e]; exact three

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem defect_not_clustered : ¬ Clustered defect := by
  intro c
  let i : Fin punctured.sum ⊕ Unit := .inl ⟨24,by decide⟩
  let j : Fin punctured.sum ⊕ Unit := .inr ()
  let k : Fin punctured.sum ⊕ Unit := .inl ⟨23,by decide⟩
  have e : defect k i ≠ defect k j := by decide +kernel
  exact e (c.twins i j (by decide) (by decide +kernel) k (by decide) (by decide))

theorem canonical_extension {L : List ℕ} (valid : fits 26 L = true) (total : L.sum = 26)
    (c : Clustered (model 6 L)) {x : Fin L.sum → ℚ} (h : Ordinary x)
    (big : cutoff ≤ (face (model 6 L) x 27).det) :
    Clustered (face (model 6 L) x 27) ∨ Orbit (face (model 6 L) x 27) defect := by
  have hit := large_of_det valid total h (S:=critical) (by decide) big
  rcases crown_only valid total (digits_valid _ _) hit with s|⟨e,v⟩
  · have pd := (realization (h:=6) (by decide) valid (by omega)).1.pd
    exact .inl (compatible_face pd c h (simple_compatible h s))
  · subst L
    exact .inr (digits_orbit h special_letters (v.trans special_digits.symm) 27)

end Order27.Extensions
