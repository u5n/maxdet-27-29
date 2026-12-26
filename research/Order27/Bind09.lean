import Archive27.Data.P058
import Archive27.Data.P060
import Archive27.Data.P062
import Archive27.Data.P079
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label36_ok : Certified label36 := by
  refine bind_label label36 Archive27.Data.row2789.G
    [-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1]
    [0,1,2,3,4,5,6,24,7,8,9,10,15,16,17,20,21,11,12,13,14,18,19,22,23,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row2789.exclude Archive27.Data.row2789_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label37_ok : Certified label37 := by
  refine bind_label label37 Archive27.Data.row3811.G
    [3,3,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,8,9,10,7,16,14,15,17,18,19,11,12,13,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row3811.exclude Archive27.Data.row3811_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label38_ok : Certified label38 := by
  refine bind_label label38 Archive27.Data.row2895.G
    [-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,13,14,15,16,20,21,22,8,9,10,11,12,17,18,19,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row2895.exclude Archive27.Data.row2895_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label39_ok : Certified label39 := by
  refine bind_label label39 Archive27.Data.row3013.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,23,24,16,13,14,15,17,18,19,20,21,22,26,25]
    (by decide) (.inr (fun s => Archive27.Data.row3013.exclude Archive27.Data.row3013_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
