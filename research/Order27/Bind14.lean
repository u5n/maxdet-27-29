import Archive27.Data.P016
import Archive27.Data.P061
import Archive27.Data.P077
import Archive27.Data.P079
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label56_ok : Certified label56 := by
  refine bind_label label56 Archive27.Data.row2956.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,3,3,3,-1,-1]
    [0,1,2,3,4,5,6,7,11,12,13,16,14,15,17,18,19,8,9,10,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row2956.exclude Archive27.Data.row2956_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label57_ok : Certified label57 := by
  refine bind_label label57 Archive27.Data.row3715.G
    [3,3,3,3,3,3,3,-5,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,26,8,9,7,10,11,12,13,14,15,16,17,18,19,20,21,22,24,23,25]
    (by decide) (.inr (fun s => Archive27.Data.row3715.exclude Archive27.Data.row3715_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label58_ok : Certified label58 := by
  refine bind_label label58 Archive27.Data.row3808.G
    [3,3,3,3,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,8,9,7,25,10,11,12,13,14,15,16,17,18,19,20,21,22,24,23,26]
    (by decide) (.inr (fun s => Archive27.Data.row3808.exclude Archive27.Data.row3808_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label59_ok : Certified label59 := by
  refine bind_label label59 Archive27.Data.row0782.G
    [3,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [23,5,6,7,8,9,24,10,11,12,13,14,15,16,17,18,19,26,0,1,2,3,4,20,21,22,25]
    (by decide) (.inr (fun s => Archive27.Data.row0782.exclude Archive27.Data.row0782_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
