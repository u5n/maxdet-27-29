import Archive27.Data.P042
import Archive27.Data.P074
import Archive27.Matrix
import Order27.Bindings
import Order27.FourKeys

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem label64_ok : Certified label64 := by
  refine bind_label label64 Archive27.Data.row3584.G
    [3,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,3]
    [24,0,1,2,3,4,25,5,6,7,11,12,13,16,14,15,8,9,10,17,18,19,20,21,22,26,23]
    (by decide) (.inr (fun s => Archive27.Data.row3584.exclude Archive27.Data.row3584_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label65_ok : Certified label65 := by
  refine bind_label label65 Archive27.Data.row2017.G
    [-1,-1,-1,-1,-1,-1,3,3,3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1,3,-1,-1]
    [0,1,2,3,4,5,8,6,7,20,9,10,11,12,13,14,16,17,15,21,24,22,25,23,26,19,18]
    (by decide) (.inr (fun s => Archive27.Data.row2017.exclude Archive27.Data.row2017_ok s)) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label66_ok : Certified label66 := by
  refine bind_label label66 Order27.target
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,3]
    [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5]
    (by decide) (.inl rfl) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem label67_ok : Certified label67 := by
  refine bind_label label67 Order27.target
    [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,3,3,3]
    [6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,1,2,3,4,5,20,21,22,23,24,25,26]
    (by decide) (.inl rfl) ?_ ?_ ?_ ?_
  · unfold Letters
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Four
