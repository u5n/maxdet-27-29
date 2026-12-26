import Archive27.Data.P062
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label24_ok : Certified label24 := by
  refine bind_label label24 Archive27.Extra.row13.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,3,3,3,3,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row13.exclude Archive27.Extra.row13_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label25_ok : Certified label25 := by
  refine bind_label label25 Archive27.Data.row3016.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,4,5,6,7,8,9,10,11,22,23,12,13,14,16,17,15,18,19,20,21,24,25,26]
    (by decide) (.inr (fun s => Archive27.Data.row3016.exclude Archive27.Data.row3016_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label26_ok : Certified label26 := by
  refine bind_label label26 Archive27.Extra.row14.G
    [3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row14.exclude Archive27.Extra.row14_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label27_ok : Certified label27 := by
  refine bind_label label27 Archive27.Extra.row15.G
    [-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row15.exclude Archive27.Extra.row15_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
