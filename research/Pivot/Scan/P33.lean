import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test165W0 : four (-3) 1 (-3) 1 5 (-11) = true := by decide +kernel
theorem test165W1 : four (-3) 1 (-3) 1 5 (-7) = true := by decide +kernel
theorem test165W2 : four (-3) 1 (-3) 1 5 (-3) = true := by decide +kernel
theorem test165W3 : four (-3) 1 (-3) 1 5 1 = true := by decide +kernel
theorem test165W4 : four (-3) 1 (-3) 1 5 5 = true := by decide +kernel
theorem test165W5 : four (-3) 1 (-3) 1 5 9 = true := by decide +kernel
theorem test165W6 : four (-3) 1 (-3) 1 5 13 = true := by decide +kernel
theorem checked165 : line (-3) 1 (-3) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test165W0,test165W1,test165W2,test165W3,test165W4,test165W5,test165W6]
theorem test094W0 : four (-3) (-3) 5 1 1 (-11) = true := by decide +kernel
theorem test094W1 : four (-3) (-3) 5 1 1 (-7) = true := by decide +kernel
theorem test094W2 : four (-3) (-3) 5 1 1 (-3) = true := by decide +kernel
theorem test094W3 : four (-3) (-3) 5 1 1 1 = true := by decide +kernel
theorem test094W4 : four (-3) (-3) 5 1 1 5 = true := by decide +kernel
theorem test094W5 : four (-3) (-3) 5 1 1 9 = true := by decide +kernel
theorem test094W6 : four (-3) (-3) 5 1 1 13 = true := by decide +kernel
theorem checked094 : line (-3) (-3) 5 1 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test094W0,test094W1,test094W2,test094W3,test094W4,test094W5,test094W6]
theorem checked008 : three (-3) 1 (-7) = true := by decide +kernel
theorem checked097 : line (-3) (-3) 5 1 13 = true := by decide +kernel
theorem checked137 : line (-3) 1 (-11) 1 5 = true := by decide +kernel
theorem checked201 : line (-3) 1 9 (-3) 9 = true := by decide +kernel
theorem checked245 : line 1 (-3) (-7) 1 (-11) = true := by decide +kernel
theorem checked306 : line 1 (-3) 9 1 9 = true := by decide +kernel
theorem checked374 : line 1 1 1 1 1 = true := by decide +kernel

end Pivot.Scalar
