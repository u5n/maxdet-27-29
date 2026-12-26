import Archive27.Data.P054
import Archive27.Data.P068
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label44_ok : Certified label44 := by
  refine bind_label label44 Archive27.Data.row3284.G
    [3,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,3]
    [20,0,1,2,3,4,18,19,9,10,11,8,5,6,7,12,13,14,16,17,15,25,21,26,22,24,23]
    (by decide) (.inr (fun s => Archive27.Data.row3284.exclude Archive27.Data.row3284_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label45_ok : Certified label45 := by
  refine bind_label label45 Archive27.Data.row2594.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3,3,3,3,3,3,3,-1]
    [0,1,2,3,4,5,10,11,12,13,16,17,14,15,21,22,24,23,8,9,6,7,18,19,20,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row2594.exclude Archive27.Data.row2594_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label46_ok : Certified label46 := by
  refine bind_label label46 Archive27.Extra.row21.G
    [-1,-1,-1,-1,-1,-5,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row21.exclude Archive27.Extra.row21_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label47_ok : Certified label47 := by
  refine bind_label label47 Archive27.Extra.row21.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,-1,-1,-1,-1,-5]
    [0,1,2,3,4,11,12,13,10,16,17,14,15,19,20,21,18,6,7,8,9,22,23,25,24,26,5]
    (by decide) (.inr (fun s => Archive27.Extra.row21.exclude Archive27.Extra.row21_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
