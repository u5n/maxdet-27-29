import Archive27.Data.P016
import Archive27.Data.P075
import Archive27.Data.P076
import Archive27.Data.P077
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label60_ok : Certified label60 := by
  refine bind_label label60 Archive27.Data.row0811.G
    [3,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3]
    [24,5,6,7,8,9,25,10,11,12,13,14,26,15,16,17,18,19,0,1,2,3,4,20,21,22,23]
    (by decide) (.inr (fun s => Archive27.Data.row0811.exclude Archive27.Data.row0811_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label61_ok : Certified label61 := by
  refine bind_label label61 Archive27.Data.row3738.G
    [3,3,3,3,3,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,4,25,26,5,6,7,8,9,10,11,12,13,16,14,15,17,18,19,20,21,22,23,24]
    (by decide) (.inr (fun s => Archive27.Data.row3738.exclude Archive27.Data.row3738_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label62_ok : Certified label62 := by
  refine bind_label label62 Archive27.Data.row3618.G
    [3,3,3,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,6,7,8,25,3,4,5,9,10,11,12,13,14,16,17,15,18,19,20,21,22,23,26,24]
    (by decide) (.inr (fun s => Archive27.Data.row3618.exclude Archive27.Data.row3618_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label63_ok : Certified label63 := by
  refine bind_label label63 Archive27.Data.row3680.G
    [3,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3]
    [25,0,1,2,3,4,20,21,18,19,5,6,7,8,9,10,11,12,13,14,15,16,17,24,23,22,26]
    (by decide) (.inr (fun s => Archive27.Data.row3680.exclude Archive27.Data.row3680_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
