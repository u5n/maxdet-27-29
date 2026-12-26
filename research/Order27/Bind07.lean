import Archive27.Data.P022
import Archive27.Data.P062
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label28_ok : Certified label28 := by
  refine bind_label label28 Archive27.Extra.row16.G
    [3,3,3,3,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row16.exclude Archive27.Extra.row16_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label29_ok : Certified label29 := by
  refine bind_label label29 Archive27.Data.row1103.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,7]
    [0,1,2,3,4,5,8,9,6,7,10,11,12,13,16,17,14,15,18,19,20,21,24,22,23,26,25]
    (by decide) (.inr (fun s => Archive27.Data.row1103.exclude Archive27.Data.row1103_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label30_ok : Certified label30 := by
  refine bind_label label30 Archive27.Extra.row17.G
    [3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row17.exclude Archive27.Extra.row17_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label31_ok : Certified label31 := by
  refine bind_label label31 Archive27.Data.row3008.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,3]
    [0,1,2,3,4,5,6,7,8,24,9,10,11,12,13,14,16,15,17,18,19,20,23,26,21,22,25]
    (by decide) (.inr (fun s => Archive27.Data.row3008.exclude Archive27.Data.row3008_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
