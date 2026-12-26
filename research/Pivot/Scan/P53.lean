import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test274W0 : four 1 (-3) 1 1 (-7) (-11) = true := by decide +kernel
theorem test274W1 : four 1 (-3) 1 1 (-7) (-7) = true := by decide +kernel
theorem test274W2 : four 1 (-3) 1 1 (-7) (-3) = true := by decide +kernel
theorem test274W3 : four 1 (-3) 1 1 (-7) 1 = true := by decide +kernel
theorem test274W4 : four 1 (-3) 1 1 (-7) 5 = true := by decide +kernel
theorem test274W5 : four 1 (-3) 1 1 (-7) 9 = true := by decide +kernel
theorem test274W6 : four 1 (-3) 1 1 (-7) 13 = true := by decide +kernel
theorem checked274 : line 1 (-3) 1 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test274W0,test274W1,test274W2,test274W3,test274W4,test274W5,test274W6]
theorem test339W0 : four 1 1 (-7) (-3) 1 (-11) = true := by decide +kernel
theorem test339W1 : four 1 1 (-7) (-3) 1 (-7) = true := by decide +kernel
theorem test339W2 : four 1 1 (-7) (-3) 1 (-3) = true := by decide +kernel
theorem test339W3 : four 1 1 (-7) (-3) 1 1 = true := by decide +kernel
theorem test339W4 : four 1 1 (-7) (-3) 1 5 = true := by decide +kernel
theorem test339W5 : four 1 1 (-7) (-3) 1 9 = true := by decide +kernel
theorem test339W6 : four 1 1 (-7) (-3) 1 13 = true := by decide +kernel
theorem checked339 : line 1 1 (-7) (-3) 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test339W0,test339W1,test339W2,test339W3,test339W4,test339W5,test339W6]
theorem test233W0 : four 1 (-3) (-11) 1 (-3) (-11) = true := by decide +kernel
theorem test233W1 : four 1 (-3) (-11) 1 (-3) (-7) = true := by decide +kernel
theorem test233W2 : four 1 (-3) (-11) 1 (-3) (-3) = true := by decide +kernel
theorem test233W3 : four 1 (-3) (-11) 1 (-3) 1 = true := by decide +kernel
theorem test233W4 : four 1 (-3) (-11) 1 (-3) 5 = true := by decide +kernel
theorem test233W5 : four 1 (-3) (-11) 1 (-3) 9 = true := by decide +kernel
theorem test233W6 : four 1 (-3) (-11) 1 (-3) 13 = true := by decide +kernel
theorem checked233 : line 1 (-3) (-11) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test233W0,test233W1,test233W2,test233W3,test233W4,test233W5,test233W6]
theorem checked131 : line (-3) 1 (-11) (-3) 9 = true := by decide +kernel
theorem checked197 : line (-3) 1 9 (-3) (-7) = true := by decide +kernel
theorem checked241 : line 1 (-3) (-7) (-3) 1 = true := by decide +kernel
theorem checked302 : line 1 (-3) 9 1 (-7) = true := by decide +kernel
theorem checked370 : line 1 1 1 (-3) 13 = true := by decide +kernel

end Pivot.Scalar
