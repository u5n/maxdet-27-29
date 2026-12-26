import Archive27.Data.P008
import Archive27.Data.P078
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label16_ok : Certified label16 := by
  refine bind_label label16 Archive27.Data.row3787.G
    [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1]
    [26,0,1,2,3,4,5,8,6,7,9,10,11,12,13,14,16,17,15,18,19,24,20,21,22,23,25]
    (by decide) (.inr (fun s => Archive27.Data.row3787.exclude Archive27.Data.row3787_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label17_ok : Certified label17 := by
  refine bind_label label17 Archive27.Extra.row09.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-5,-1,-1,-1,-1,-1,-1,3,3,3]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row09.exclude Archive27.Extra.row09_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label18_ok : Certified label18 := by
  refine bind_label label18 Archive27.Data.row0430.G
    [3,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [26,4,5,6,7,0,1,2,3,17,18,24,23,8,9,10,11,12,13,16,14,15,19,20,21,22,25]
    (by decide) (.inr (fun s => Archive27.Data.row0430.exclude Archive27.Data.row0430_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label19_ok : Certified label19 := by
  refine bind_label label19 Archive27.Extra.row10.G
    [3,3,3,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row10.exclude Archive27.Extra.row10_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
