import Cover.Odd.Bundles.U000
import Cover.Odd.Bundles.U001
import Cover.Odd.Bundles.U002
import Cover.Odd.Bundles.U003
import Cover.Odd.Bundles.U004
import Cover.Odd.Bundles.U005
import Cover.Odd.Bundles.U006
import Cover.Odd.Bundles.U007
import Cover.Odd.Bundles.U008
import Cover.Odd.Bundles.U009
import Cover.Odd.Bundles.U010

namespace Upper29.Cover.OddLift
set_option maxRecDepth 4000
set_option maxHeartbeats 20000000

noncomputable def collection : Bundle :=
  (Bundle.pair (Bundle.pair (Bundle.pair blockU000
    blockU001)
    (Bundle.pair blockU002
    (Bundle.pair blockU003
    blockU004)))
    (Bundle.pair (Bundle.pair blockU005
    (Bundle.pair blockU006
    blockU007))
    (Bundle.pair blockU008
    (Bundle.pair blockU009
    blockU010))))

theorem count : collection.rows.length = 21730 := by rw [collection.size];rfl

end Upper29.Cover.OddLift
