import Archive27.Data.P009
import Archive27.Data.P010
import Archive27.Data.P023
import Archive27.Data.P076
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label08_ok : Certified label08 := by
  refine bind_label label08 Archive27.Data.row0445.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,3,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,14,15,17,18,19,24,20,21,22,23,26,25]
    (by decide) (.inr (fun s => Archive27.Data.row0445.exclude Archive27.Data.row0445_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label09_ok : Certified label09 := by
  refine bind_label label09 Archive27.Data.row1121.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3,3,3,3,-1,-1,-1,3]
    [0,1,2,3,4,5,8,9,6,7,10,11,12,13,24,23,21,22,16,17,14,15,18,19,20,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row1121.exclude Archive27.Data.row1121_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label10_ok : Certified label10 := by
  refine bind_label label10 Archive27.Data.row3682.G
    [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1]
    [25,0,1,2,3,4,8,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26]
    (by decide) (.inr (fun s => Archive27.Data.row3682.exclude Archive27.Data.row3682_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label11_ok : Certified label11 := by
  refine bind_label label11 Archive27.Data.row0490.G
    [-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,3,3,-1]
    [0,1,2,3,4,22,23,19,20,21,8,5,6,7,9,10,11,12,24,13,14,15,16,17,18,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row0490.exclude Archive27.Data.row0490_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
