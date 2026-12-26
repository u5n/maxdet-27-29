import Archive27.Data.P058
import Archive27.Data.P069
import Archive27.Data.P075
import Archive27.Data.P077
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label52_ok : Certified label52 := by
  refine bind_label label52 Archive27.Data.row3715.G
    [-5,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1]
    [25,0,1,2,3,4,5,6,10,11,12,13,14,15,16,17,18,8,9,7,19,20,21,22,24,23,26]
    (by decide) (.inr (fun s => Archive27.Data.row3715.exclude Archive27.Data.row3715_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label53_ok : Certified label53 := by
  refine bind_label label53 Archive27.Data.row3647.G
    [3,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3]
    [0,1,2,3,4,5,22,23,8,6,7,9,10,11,12,13,14,16,17,15,18,19,20,21,25,26,24]
    (by decide) (.inr (fun s => Archive27.Data.row3647.exclude Archive27.Data.row3647_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label54_ok : Certified label54 := by
  refine bind_label label54 Archive27.Data.row3323.G
    [3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,3]
    [19,20,0,1,2,3,4,5,8,6,7,9,10,11,12,13,14,26,21,22,16,15,17,18,25,24,23]
    (by decide) (.inr (fun s => Archive27.Data.row3323.exclude Archive27.Data.row3323_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label55_ok : Certified label55 := by
  refine bind_label label55 Archive27.Data.row2812.G
    [-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1,3,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,24,14,15,25,16,17,26,18,19,12,13,20,8,9,10,11,21,22,23]
    (by decide) (.inr (fun s => Archive27.Data.row2812.exclude Archive27.Data.row2812_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
