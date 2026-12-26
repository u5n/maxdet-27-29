import Archive27.Data.P080
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label40_ok : Certified label40 := by
  refine bind_label label40 Archive27.Extra.row18.G
    [3,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row18.exclude Archive27.Extra.row18_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label41_ok : Certified label41 := by
  refine bind_label label41 Archive27.Extra.row19.G
    [3,3,3,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row19.exclude Archive27.Extra.row19_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label42_ok : Certified label42 := by
  refine bind_label label42 Archive27.Extra.row20.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3,3,-1,-1,3,3,-1,-1,-1,-1,3]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row20.exclude Archive27.Extra.row20_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label43_ok : Certified label43 := by
  refine bind_label label43 Archive27.Data.row3849.G
    [3,3,3,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,23,24,17,18,8,9,10,4,5,6,7,11,12,13,16,14,15,19,20,21,22,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row3849.exclude Archive27.Data.row3849_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
