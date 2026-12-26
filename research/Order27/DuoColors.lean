import Order27.DuoTable
import Order27.DuoBinding

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem duo00_ok : Good duo00 := by
  refine verify duo00 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 24 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,18,22,22,0,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo01_ok : Good duo01 := by
  refine verify duo01 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 24 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,18,22,22,0,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo02_ok : Good duo02 := by
  refine verify duo02 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 24 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,22,22,0,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo03_ok : Good duo03 := by
  refine verify duo03 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 24 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,22,22,0,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo04_ok : Good duo04 := swapped
theorem duo05_ok : Good duo05 := direct
theorem duo06_ok : Good duo06 := by
  refine verify duo06 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,22,22,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo07_ok : Good duo07 := by
  refine verify duo07 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,19,0,24,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo08_ok : Good duo08 := by
  refine verify duo08 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,19,0,24,25,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo09_ok : Good duo09 := by
  refine verify duo09 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,19,0,24,25,25] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo10_ok : Good duo10 := by
  refine verify duo10 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,20,0,24,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo11_ok : Good duo11 := by
  refine verify duo11 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,20,0,24,25,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo12_ok : Good duo12 := by
  refine verify duo12 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,20,0,24,25,25] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo13_ok : Good duo13 := by
  refine verify duo13 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 24 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,18,22,22,0,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo14_ok : Good duo14 := by
  refine verify duo14 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 24 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,18,22,22,0,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo15_ok : Good duo15 := by
  refine verify duo15 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 23 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,19,19,0,24,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo16_ok : Good duo16 := by
  refine verify duo16 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 23 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,19,19,0,24,25,25] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo17_ok : Good duo17 := by
  refine verify duo17 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 23 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,20,20,0,24,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem duo18_ok : Good duo18 := by
  refine verify duo18 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 23 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,20,20,0,24,25,25] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel


theorem all_good : ∀ k ∈ table, Good k := by
  simp only [table,List.forall_mem_cons]
  exact ⟨duo00_ok, duo01_ok, duo02_ok, duo03_ok, duo04_ok, duo05_ok, duo06_ok, duo07_ok, duo08_ok, duo09_ok, duo10_ok, duo11_ok, duo12_ok, duo13_ok, duo14_ok, duo15_ok, duo16_ok, duo17_ok, duo18_ok, by simp⟩

end Order27.Duo
