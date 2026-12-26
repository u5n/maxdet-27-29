import Cover.Chain
import Cover.Lift26
import Cover.Axis
import Cover.Retain27

/-!
Combine the three independently verified layers at the original cut.
This statement has no requirement on the orientation of the input.
-/
namespace Upper29.Cover.Ends
open Exact Matrix

theorem passed : Pass := ⟨coverage26,Sprint.flows,Filter.retain27⟩

theorem to_core {X : Sq 29} (s : Signs X) (high : cut < X.det.natAbs) :
    ∃ Y : Sq 29, Y.det.natAbs = X.det.natAbs ∧ Potential Y ∧
      ∃ R i j, Maximum (gram Y) R ∧ In fit27 27 (gram Y) R ∧ Joined (gram Y) goal R i j := by
  obtain ⟨Y,eq,p⟩ := orientation s high
  exact ⟨Y,eq,p,passed.reduction p⟩

end Upper29.Cover.Ends
