import Order27.TriTable
import Order27.DuoBinding

namespace Order27.Tri

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem item000_ok : Duo.Good item000 := by
  refine Duo.verify item000 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,4,4,4,4,8,8,8,8,12,12,12,12,16,16,16,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item001_ok : Duo.Good item001 := by
  refine Duo.verify item001 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,4,4,4,4,8,8,8,8,12,12,12,12,16,16,16,16,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item002_ok : Duo.Good item002 := by
  refine Duo.verify item002 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,16,16,16,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item003_ok : Duo.Good item003 := by
  refine Duo.verify item003 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item004_ok : Duo.Good item004 := by
  refine Duo.verify item004 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item005_ok : Duo.Good item005 := by
  refine Duo.verify item005 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 23 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,21,22,0,22,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item006_ok : Duo.Good item006 := by
  refine Duo.verify item006 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 22 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,21,0,23,23,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item007_ok : Duo.Good item007 := by
  refine Duo.verify item007 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item008_ok : Duo.Good item008 := by
  refine Duo.verify item008 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,23,23,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item009_ok : Duo.Good item009 := by
  refine Duo.verify item009 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item010_ok : Duo.Good item010 := by
  refine Duo.verify item010 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,21,0,23,21,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item011_ok : Duo.Good item011 := by
  refine Duo.verify item011 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

end Order27.Tri
