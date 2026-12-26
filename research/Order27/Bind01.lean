import Archive27.Data.P058
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label04_ok : Certified label04 := by
  refine bind_label label04 Archive27.Extra.row03.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,3,3,3,-1,-1,-1,-1,-1,-1]
    [8,5,6,7,9,10,11,12,16,13,14,15,26,17,18,19,1,2,3,4,20,21,22,23,24,25,0]
    (by decide) (.inr (fun s => Archive27.Extra.row03.exclude Archive27.Extra.row03_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label05_ok : Certified label05 := by
  refine bind_label label05 Archive27.Extra.row04.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,3,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row04.exclude Archive27.Extra.row04_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label06_ok : Certified label06 := by
  refine bind_label label06 Archive27.Extra.row05.G
    [3,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row05.exclude Archive27.Extra.row05_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label07_ok : Certified label07 := by
  refine bind_label label07 Archive27.Data.row2822.G
    [-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,20,21,22,23,24,25,8,9,10,11,12,13,16,14,15,17,18,19,26]
    (by decide) (.inr (fun s => Archive27.Data.row2822.exclude Archive27.Data.row2822_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
