import Archive27.Data.P059
import Archive27.Data.P073
import Archive27.Extra
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label20_ok : Certified label20 := by
  refine bind_label label20 Archive27.Extra.row11.G
    [3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row11.exclude Archive27.Extra.row11_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label21_ok : Certified label21 := by
  refine bind_label label21 Archive27.Extra.row12.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3,-1,-1,3,-1,-1,3,3,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    (by decide) (.inr (fun s => Archive27.Extra.row12.exclude Archive27.Extra.row12_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label22_ok : Certified label22 := by
  refine bind_label label22 Archive27.Data.row2864.G
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1]
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,15,18,19,20,21,22,23,25,26,24]
    (by decide) (.inr (fun s => Archive27.Data.row2864.exclude Archive27.Data.row2864_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label23_ok : Certified label23 := by
  refine bind_label label23 Archive27.Data.row3510.G
    [3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1]
    [23,0,1,2,3,4,5,8,9,6,7,10,11,12,24,13,14,25,16,15,17,18,19,20,21,22,26]
    (by decide) (.inr (fun s => Archive27.Data.row3510.exclude Archive27.Data.row3510_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
