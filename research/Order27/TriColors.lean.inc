import Order27.TriColor00

namespace Order27.Tri

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem item012_ok : Duo.Good item012 := by
  refine Duo.verify item012 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item013_ok : Duo.Good item013 := by
  refine Duo.verify item013 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 23 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item014_ok : Duo.Good item014 := by
  refine Duo.verify item014 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,22,24,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item015_ok : Duo.Good item015 := by
  refine Duo.verify item015 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 21 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,0,22,22,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item016_ok : Duo.Good item016 := by
  refine Duo.verify item016 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 23 [0,0,0,0,0,5,5,5,5,9,9,9,9,13,13,13,13,17,17,17,17,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item017_ok : Duo.Good item017 := by
  refine Duo.verify item017 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,13,13,13,16,16,16,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item018_ok : Duo.Good item018 := by
  refine Duo.verify item018 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,17,17,17,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item019_ok : Duo.Good item019 := by
  refine Duo.verify item019 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item020_ok : Duo.Good item020 := by
  refine Duo.verify item020 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item021_ok : Duo.Good item021 := by
  refine Duo.verify item021 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,21,22,0,22,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item022_ok : Duo.Good item022 := by
  refine Duo.verify item022 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,21,0,23,23,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item023_ok : Duo.Good item023 := by
  refine Duo.verify item023 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item024_ok : Duo.Good item024 := by
  refine Duo.verify item024 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,0,22,23,23,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item025_ok : Duo.Good item025 := by
  refine Duo.verify item025 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item026_ok : Duo.Good item026 := by
  refine Duo.verify item026 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,21,0,23,21,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item027_ok : Duo.Good item027 := by
  refine Duo.verify item027 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item028_ok : Duo.Good item028 := by
  refine Duo.verify item028 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item029_ok : Duo.Good item029 := by
  refine Duo.verify item029 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,0,22,22,24,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item030_ok : Duo.Good item030 := by
  refine Duo.verify item030 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,0,22,22,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item031_ok : Duo.Good item031 := by
  refine Duo.verify item031 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item032_ok : Duo.Good item032 := by
  refine Duo.verify item032 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1,-1] 18 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,0,19,19,21,21,21,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item033_ok : Duo.Good item033 := by
  refine Duo.verify item033 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,0,21,21,21,18,18] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item034_ok : Duo.Good item034 := by
  refine Duo.verify item034 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,18,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item035_ok : Duo.Good item035 := by
  refine Duo.verify item035 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,18,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item036_ok : Duo.Good item036 := by
  refine Duo.verify item036 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,14,14,14,14,18,18,18,18,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item037_ok : Duo.Good item037 := by
  refine Duo.verify item037 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item038_ok : Duo.Good item038 := by
  refine Duo.verify item038 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,18,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item039_ok : Duo.Good item039 := by
  refine Duo.verify item039 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,18,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item040_ok : Duo.Good item040 := by
  refine Duo.verify item040 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,18,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item041_ok : Duo.Good item041 := by
  refine Duo.verify item041 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,18,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item042_ok : Duo.Good item042 := by
  refine Duo.verify item042 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,18,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item043_ok : Duo.Good item043 := by
  refine Duo.verify item043 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,18,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item044_ok : Duo.Good item044 := by
  refine Duo.verify item044 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,18,18,0,21,21,21,18,18] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item045_ok : Duo.Good item045 := by
  refine Duo.verify item045 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1,-1,-1,-1] 17 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,0,18,18,18,21,21,21,15,15] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item046_ok : Duo.Good item046 := by
  refine Duo.verify item046 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item047_ok : Duo.Good item047 := by
  refine Duo.verify item047 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item048_ok : Duo.Good item048 := by
  refine Duo.verify item048 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item049_ok : Duo.Good item049 := by
  refine Duo.verify item049 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,21,22,0,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item050_ok : Duo.Good item050 := by
  refine Duo.verify item050 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,3,-1] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,21,0,23,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item051_ok : Duo.Good item051 := by
  refine Duo.verify item051 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3,-1,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,23,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item052_ok : Duo.Good item052 := by
  refine Duo.verify item052 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item053_ok : Duo.Good item053 := by
  refine Duo.verify item053 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item054_ok : Duo.Good item054 := by
  refine Duo.verify item054 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item055_ok : Duo.Good item055 := by
  refine Duo.verify item055 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,-1] 19 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,0,20,21,21,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item056_ok : Duo.Good item056 := by
  refine Duo.verify item056 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1,3] 19 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,0,20,21,21,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item057_ok : Duo.Good item057 := by
  refine Duo.verify item057 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,3] 23 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,21,21,0,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item058_ok : Duo.Good item058 := by
  refine Duo.verify item058 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item059_ok : Duo.Good item059 := by
  refine Duo.verify item059 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,23,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item060_ok : Duo.Good item060 := by
  refine Duo.verify item060 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item061_ok : Duo.Good item061 := by
  refine Duo.verify item061 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,19,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item062_ok : Duo.Good item062 := by
  refine Duo.verify item062 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,19,19,0,22,22,19,19] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item063_ok : Duo.Good item063 := by
  refine Duo.verify item063 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item064_ok : Duo.Good item064 := by
  refine Duo.verify item064 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item065_ok : Duo.Good item065 := by
  refine Duo.verify item065 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item066_ok : Duo.Good item066 := by
  refine Duo.verify item066 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item067_ok : Duo.Good item067 := by
  refine Duo.verify item067 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item068_ok : Duo.Good item068 := by
  refine Duo.verify item068 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item069_ok : Duo.Good item069 := by
  refine Duo.verify item069 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item070_ok : Duo.Good item070 := by
  refine Duo.verify item070 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,24,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item071_ok : Duo.Good item071 := by
  refine Duo.verify item071 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,0,22,23,20,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item072_ok : Duo.Good item072 := by
  refine Duo.verify item072 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item073_ok : Duo.Good item073 := by
  refine Duo.verify item073 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item074_ok : Duo.Good item074 := by
  refine Duo.verify item074 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item075_ok : Duo.Good item075 := by
  refine Duo.verify item075 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item076_ok : Duo.Good item076 := by
  refine Duo.verify item076 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,20,20,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item077_ok : Duo.Good item077 := by
  refine Duo.verify item077 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,22,24,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item078_ok : Duo.Good item078 := by
  refine Duo.verify item078 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 20 [0,0,0,0,0,5,5,5,5,5,10,10,10,10,10,15,15,15,15,15,0,21,22,22,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item079_ok : Duo.Good item079 := by
  refine Duo.verify item079 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,17,17,17,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item080_ok : Duo.Good item080 := by
  refine Duo.verify item080 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item081_ok : Duo.Good item081 := by
  refine Duo.verify item081 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item082_ok : Duo.Good item082 := by
  refine Duo.verify item082 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item083_ok : Duo.Good item083 := by
  refine Duo.verify item083 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item084_ok : Duo.Good item084 := by
  refine Duo.verify item084 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,3] 23 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item085_ok : Duo.Good item085 := by
  refine Duo.verify item085 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 23 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,21,21,0,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item086_ok : Duo.Good item086 := by
  refine Duo.verify item086 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,0,21,21,21,18,18] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item087_ok : Duo.Good item087 := by
  refine Duo.verify item087 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,18,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item088_ok : Duo.Good item088 := by
  refine Duo.verify item088 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,18,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item089_ok : Duo.Good item089 := by
  refine Duo.verify item089 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,10,10,10,10,14,14,14,14,18,18,18,18,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item090_ok : Duo.Good item090 := by
  refine Duo.verify item090 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,18,18,18,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item091_ok : Duo.Good item091 := by
  refine Duo.verify item091 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,18,18,18,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item092_ok : Duo.Good item092 := by
  refine Duo.verify item092 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,18,18,18,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item093_ok : Duo.Good item093 := by
  refine Duo.verify item093 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item094_ok : Duo.Good item094 := by
  refine Duo.verify item094 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item095_ok : Duo.Good item095 := by
  refine Duo.verify item095 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item096_ok : Duo.Good item096 := by
  refine Duo.verify item096 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item097_ok : Duo.Good item097 := by
  refine Duo.verify item097 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,19,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item098_ok : Duo.Good item098 := by
  refine Duo.verify item098 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,15,15,15,15,19,19,19,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item099_ok : Duo.Good item099 := by
  refine Duo.verify item099 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,19,19,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item100_ok : Duo.Good item100 := by
  refine Duo.verify item100 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,19,19,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item101_ok : Duo.Good item101 := by
  refine Duo.verify item101 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,19,19,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item102_ok : Duo.Good item102 := by
  refine Duo.verify item102 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item103_ok : Duo.Good item103 := by
  refine Duo.verify item103 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,19,19,19,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item104_ok : Duo.Good item104 := by
  refine Duo.verify item104 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,19,19,19,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item105_ok : Duo.Good item105 := by
  refine Duo.verify item105 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item106_ok : Duo.Good item106 := by
  refine Duo.verify item106 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item107_ok : Duo.Good item107 := by
  refine Duo.verify item107 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item108_ok : Duo.Good item108 := by
  refine Duo.verify item108 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 20 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,0,21,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item109_ok : Duo.Good item109 := by
  refine Duo.verify item109 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,0,21,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item110_ok : Duo.Good item110 := by
  refine Duo.verify item110 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,0,21,22,23,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item111_ok : Duo.Good item111 := by
  refine Duo.verify item111 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item112_ok : Duo.Good item112 := by
  refine Duo.verify item112 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,0,21,22,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item113_ok : Duo.Good item113 := by
  refine Duo.verify item113 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,20,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item114_ok : Duo.Good item114 := by
  refine Duo.verify item114 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,20,20,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item115_ok : Duo.Good item115 := by
  refine Duo.verify item115 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,0,21,22,22,24,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item116_ok : Duo.Good item116 := by
  refine Duo.verify item116 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,0,21,22,22,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item117_ok : Duo.Good item117 := by
  refine Duo.verify item117 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item118_ok : Duo.Good item118 := by
  refine Duo.verify item118 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 23 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,21,22,0,22,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item119_ok : Duo.Good item119 := by
  refine Duo.verify item119 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,21,0,23,23,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item120_ok : Duo.Good item120 := by
  refine Duo.verify item120 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item121_ok : Duo.Good item121 := by
  refine Duo.verify item121 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,0,22,23,23,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item122_ok : Duo.Good item122 := by
  refine Duo.verify item122 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item123_ok : Duo.Good item123 := by
  refine Duo.verify item123 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,0,22,23,24,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item124_ok : Duo.Good item124 := by
  refine Duo.verify item124 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,21,0,23,21,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item125_ok : Duo.Good item125 := by
  refine Duo.verify item125 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,11,11,11,11,11,16,16,16,16,16,0,22,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item126_ok : Duo.Good item126 := by
  refine Duo.verify item126 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item127_ok : Duo.Good item127 := by
  refine Duo.verify item127 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,19,19,19,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item128_ok : Duo.Good item128 := by
  refine Duo.verify item128 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,19,19,19,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item129_ok : Duo.Good item129 := by
  refine Duo.verify item129 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,20,21,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item130_ok : Duo.Good item130 := by
  refine Duo.verify item130 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3] 21 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,20,0,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item131_ok : Duo.Good item131 := by
  refine Duo.verify item131 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1] 21 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,20,0,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item132_ok : Duo.Good item132 := by
  refine Duo.verify item132 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,3] 20 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,0,21,22,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item133_ok : Duo.Good item133 := by
  refine Duo.verify item133 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,3,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,0,21,22,23,22,22] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item134_ok : Duo.Good item134 := by
  refine Duo.verify item134 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,0,21,22,23,21,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item135_ok : Duo.Good item135 := by
  refine Duo.verify item135 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item136_ok : Duo.Good item136 := by
  refine Duo.verify item136 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,20,20,0,23,24,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item137_ok : Duo.Good item137 := by
  refine Duo.verify item137 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,20,20,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item138_ok : Duo.Good item138 := by
  refine Duo.verify item138 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,0,21,22,22,24,21] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item139_ok : Duo.Good item139 := by
  refine Duo.verify item139 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1,-1,-1] 20 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,16,16,16,16,0,21,22,22,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item140_ok : Duo.Good item140 := by
  refine Duo.verify item140 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,6,6,6,6,6,6,12,12,12,12,12,17,17,17,20,20,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item141_ok : Duo.Good item141 := by
  refine Duo.verify item141 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,0,7,7,7,7,11,11,11,11,15,15,15,15,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item142_ok : Duo.Good item142 := by
  refine Duo.verify item142 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,-1] 22 [0,0,0,0,0,0,0,7,7,7,7,11,11,11,11,15,15,15,15,19,19,19,0,23,24,24] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

theorem item143_ok : Duo.Good item143 := by
  refine Duo.verify item143 [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,3,3] 22 [0,0,0,0,0,0,0,7,7,7,7,7,12,12,12,12,16,16,16,19,19,19,0,23,23,23] ?_ ?_ ?_ ?_
  · unfold Extensions.Ordinary; decide +kernel
  · unfold Extensions.Ordinary; decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 5000000 in
theorem all_good : ∀ k ∈ table, Duo.Good k := by
  simp only [table,List.forall_mem_cons]
  exact ⟨item000_ok,
    item001_ok,
    item002_ok,
    item003_ok,
    item004_ok,
    item005_ok,
    item006_ok,
    item007_ok,
    item008_ok,
    item009_ok,
    item010_ok,
    item011_ok,
    item012_ok,
    item013_ok,
    item014_ok,
    item015_ok,
    item016_ok,
    item017_ok,
    item018_ok,
    item019_ok,
    item020_ok,
    item021_ok,
    item022_ok,
    item023_ok,
    item024_ok,
    item025_ok,
    item026_ok,
    item027_ok,
    item028_ok,
    item029_ok,
    item030_ok,
    item031_ok,
    item032_ok,
    item033_ok,
    item034_ok,
    item035_ok,
    item036_ok,
    item037_ok,
    item038_ok,
    item039_ok,
    item040_ok,
    item041_ok,
    item042_ok,
    item043_ok,
    item044_ok,
    item045_ok,
    item046_ok,
    item047_ok,
    item048_ok,
    item049_ok,
    item050_ok,
    item051_ok,
    item052_ok,
    item053_ok,
    item054_ok,
    item055_ok,
    item056_ok,
    item057_ok,
    item058_ok,
    item059_ok,
    item060_ok,
    item061_ok,
    item062_ok,
    item063_ok,
    item064_ok,
    item065_ok,
    item066_ok,
    item067_ok,
    item068_ok,
    item069_ok,
    item070_ok,
    item071_ok,
    item072_ok,
    item073_ok,
    item074_ok,
    item075_ok,
    item076_ok,
    item077_ok,
    item078_ok,
    item079_ok,
    item080_ok,
    item081_ok,
    item082_ok,
    item083_ok,
    item084_ok,
    item085_ok,
    item086_ok,
    item087_ok,
    item088_ok,
    item089_ok,
    item090_ok,
    item091_ok,
    item092_ok,
    item093_ok,
    item094_ok,
    item095_ok,
    item096_ok,
    item097_ok,
    item098_ok,
    item099_ok,
    item100_ok,
    item101_ok,
    item102_ok,
    item103_ok,
    item104_ok,
    item105_ok,
    item106_ok,
    item107_ok,
    item108_ok,
    item109_ok,
    item110_ok,
    item111_ok,
    item112_ok,
    item113_ok,
    item114_ok,
    item115_ok,
    item116_ok,
    item117_ok,
    item118_ok,
    item119_ok,
    item120_ok,
    item121_ok,
    item122_ok,
    item123_ok,
    item124_ok,
    item125_ok,
    item126_ok,
    item127_ok,
    item128_ok,
    item129_ok,
    item130_ok,
    item131_ok,
    item132_ok,
    item133_ok,
    item134_ok,
    item135_ok,
    item136_ok,
    item137_ok,
    item138_ok,
    item139_ok,
    item140_ok,
    item141_ok,
    item142_ok,
    item143_ok, by simp⟩

end Order27.Tri
