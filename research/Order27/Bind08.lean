import Archive27.Data.P062
import Archive27.Data.P075
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label32_ok : Certified label32 := by
  refine bind_label label32 Archive27.Data.row3000.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,24,25,18,19,20,21,22,23,26]
    (by decide) (.inr (fun s => Archive27.Data.row3000.exclude Archive27.Data.row3000_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label33_ok : Certified label33 := by
  refine bind_label label33 Archive27.Data.row3643.G
    [3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3]
    [23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,15,18,19,20,21,22,26,25]
    (by decide) (.inr (fun s => Archive27.Data.row3643.exclude Archive27.Data.row3643_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label34_ok : Certified label34 := by
  refine bind_label label34 Archive27.Data.row2991.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,24,14,15,16,17,18,19,20,26,21,22,23,25]
    (by decide) (.inr (fun s => Archive27.Data.row2991.exclude Archive27.Data.row2991_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label35_ok : Certified label35 := by
  refine bind_label label35 Archive27.Data.row3005.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,3,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,25,19,20,26,21,22,13,14,16,15,17,18,24,23]
    (by decide) (.inr (fun s => Archive27.Data.row3005.exclude Archive27.Data.row3005_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
