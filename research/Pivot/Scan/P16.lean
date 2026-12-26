import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test164W0 : four (-3) 1 (-3) 1 1 (-11) = true := by decide +kernel
theorem test164W1 : four (-3) 1 (-3) 1 1 (-7) = true := by decide +kernel
private theorem pool164W2 :
    pool ⟨1,1,1,1,-3,1,-3,1,1,-3⟩ false = [⟨-3,5,1,1⟩,⟨1,-7,-3,5⟩,⟨1,-7,5,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,1⟩,⟨1,1,5,-3⟩,⟨1,5,-7,1⟩] := by decide +kernel
private theorem run164W2 :
    run 128 5 ⟨60,228,68,60,-152,56,-156,44,-24,-72⟩ [⟨1,-3,1,1⟩,⟨-3,1,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,1⟩] [⟨-3,5,1,1⟩,⟨1,-7,-3,5⟩,⟨1,-7,5,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,1⟩,⟨1,1,5,-3⟩,⟨1,5,-7,1⟩] = true := by decide +kernel
theorem test164W2 : four (-3) 1 (-3) 1 1 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool164W2]
  exact run164W2

theorem test164W3 : four (-3) 1 (-3) 1 1 1 = true := by decide +kernel
private theorem pool164W4 :
    pool ⟨1,1,1,1,-3,1,-3,1,1,5⟩ false = [⟨1,-7,-3,1⟩,⟨1,-7,5,5⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,-3⟩,⟨1,1,5,1⟩] := by decide +kernel
private theorem run164W4 :
    run 128 5 ⟨60,228,84,76,-152,64,-148,52,-48,168⟩ [⟨1,-3,1,1⟩,⟨-3,1,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,5,1⟩] [⟨1,-7,-3,1⟩,⟨1,-7,5,5⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,-3⟩,⟨1,1,5,1⟩] = true := by decide +kernel
theorem test164W4 : four (-3) 1 (-3) 1 1 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool164W4]
  exact run164W4

theorem test164W5 : four (-3) 1 (-3) 1 1 9 = true := by decide +kernel
theorem test164W6 : four (-3) 1 (-3) 1 1 13 = true := by decide +kernel
theorem checked164 : line (-3) 1 (-3) 1 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test164W0,test164W1,test164W2,test164W3,test164W4,test164W5,test164W6]
theorem checked072 : line (-3) (-3) 1 (-3) (-3) = true := by decide +kernel
theorem checked111 : line (-3) (-3) 9 1 13 = true := by decide +kernel
theorem checked160 : line (-3) 1 (-3) (-3) 13 = true := by decide +kernel
theorem checked218 : line (-3) 1 13 1 (-7) = true := by decide +kernel
theorem checked273 : line 1 (-3) 1 1 (-11) = true := by decide +kernel
theorem checked323 : line 1 1 (-11) (-3) (-7) = true := by decide +kernel
theorem checked411 : line 1 1 13 (-3) 9 = true := by decide +kernel

end Pivot.Scalar
