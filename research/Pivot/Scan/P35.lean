import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test338W0 : four 1 1 (-7) (-3) (-3) (-11) = true := by decide +kernel
theorem test338W1 : four 1 1 (-7) (-3) (-3) (-7) = true := by decide +kernel
theorem test338W2 : four 1 1 (-7) (-3) (-3) (-3) = true := by decide +kernel
theorem test338W3 : four 1 1 (-7) (-3) (-3) 1 = true := by decide +kernel
theorem test338W4 : four 1 1 (-7) (-3) (-3) 5 = true := by decide +kernel
theorem test338W5 : four 1 1 (-7) (-3) (-3) 9 = true := by decide +kernel
theorem test338W6 : four 1 1 (-7) (-3) (-3) 13 = true := by decide +kernel
theorem checked338 : line 1 1 (-7) (-3) (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test338W0,test338W1,test338W2,test338W3,test338W4,test338W5,test338W6]
theorem test148W0 : four (-3) 1 (-7) 1 (-7) (-11) = true := by decide +kernel
theorem test148W1 : four (-3) 1 (-7) 1 (-7) (-7) = true := by decide +kernel
theorem test148W2 : four (-3) 1 (-7) 1 (-7) (-3) = true := by decide +kernel
theorem test148W3 : four (-3) 1 (-7) 1 (-7) 1 = true := by decide +kernel
theorem test148W4 : four (-3) 1 (-7) 1 (-7) 5 = true := by decide +kernel
theorem test148W5 : four (-3) 1 (-7) 1 (-7) 9 = true := by decide +kernel
theorem test148W6 : four (-3) 1 (-7) 1 (-7) 13 = true := by decide +kernel
theorem checked148 : line (-3) 1 (-7) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test148W0,test148W1,test148W2,test148W3,test148W4,test148W5,test148W6]
theorem checked175 : line (-3) 1 1 1 (-11) = true := by decide +kernel
theorem checked092 : line (-3) (-3) 5 1 (-7) = true := by decide +kernel
theorem checked130 : line (-3) 1 (-11) (-3) 5 = true := by decide +kernel
theorem checked196 : line (-3) 1 9 (-3) (-11) = true := by decide +kernel
theorem checked240 : line 1 (-3) (-7) (-3) (-3) = true := by decide +kernel
theorem checked301 : line 1 (-3) 9 1 (-11) = true := by decide +kernel
theorem checked369 : line 1 1 1 (-3) 9 = true := by decide +kernel

end Pivot.Scalar
