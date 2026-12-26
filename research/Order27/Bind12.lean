import Archive27.Data.P010
import Archive27.Data.P061
import Archive27.Data.P062
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label48_ok : Certified label48 := by
  refine bind_label label48 Archive27.Data.row0488.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-5,-1,-1,-1,-1,-1,-1,3,3]
    [0,1,2,3,4,8,5,6,7,9,10,11,12,21,22,19,20,23,13,14,15,16,17,18,24,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row0488.exclude Archive27.Data.row0488_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label49_ok : Certified label49 := by
  refine bind_label label49 Archive27.Data.row3019.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,4,5,6,7,8,9,20,21,10,11,12,13,14,15,16,17,18,19,23,24,25,26,22]
    (by decide) (.inr (fun s => Archive27.Data.row3019.exclude Archive27.Data.row3019_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label50_ok : Certified label50 := by
  refine bind_label label50 Archive27.Data.row2990.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,3,3,-1,-1,3,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,24,14,15,16,17,20,21,22,23,26,18,19,25]
    (by decide) (.inr (fun s => Archive27.Data.row2990.exclude Archive27.Data.row2990_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label51_ok : Certified label51 := by
  refine bind_label label51 Archive27.Data.row2953.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-5,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,-1,-1]
    [0,1,2,3,4,5,6,7,25,8,9,10,11,12,16,17,18,19,20,21,13,14,15,22,26,23,24]
    (by decide) (.inr (fun s => Archive27.Data.row2953.exclude Archive27.Data.row2953_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
