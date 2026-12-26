import Order27.TriSearch
import Order27.TriPart00
import Order27.TriPart01
import Order27.TriPart02
import Order27.TriPart03
import Order27.TriPart04
import Order27.TriPart05
import Order27.TriPart06
import Order27.TriPart07
import Order27.TriPart08
import Order27.TriColor00
import Lean
import Order27.TriProjection
import Order27.TriWitness
import Order27.TriObstruction
import Order27.PairTransfer
import Order27.PairChecked
import Order27.PairExcluded
import Order27.Deletion
import Order27.Single
import Archive27.Main
import Order27.DuoUpper
import Order27.SmoothCohn
import Order27.Witnesses

-- BEGIN TriChecked.lean.inc
namespace Order27.Tri

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf063 : survey table 21 0 2 [2,3,4,5,5,5] = true := by decide +kernel
theorem leaf036 : survey table 22 0 3 [3,3,4,4,5,5] = true := by decide +kernel
theorem leaf035 : survey table 19 0 1 [1,2,3,4,4,5,5] = true := by decide +kernel
theorem leaf072 : survey table 19 0 1 [1,1,2,5,5,5,5] = true := by decide +kernel
theorem leaf017 : survey table 18 0 1 [1,1,1,4,4,4,4,5] = true := by decide +kernel
theorem leaf059 : survey table 19 0 1 [1,2,2,4,5,5,5] = true := by decide +kernel
theorem leaf086 : survey table 21 0 2 [2,4,4,4,4,6] = true := by decide +kernel
theorem leaf069 : survey table 18 0 1 [1,1,1,1,5,5,5,5] = true := by decide +kernel
theorem leaf051 : survey table 19 0 1 [1,2,3,3,5,5,5] = true := by decide +kernel
theorem leaf052 : survey table 22 0 3 [3,3,3,5,5,5] = true := by decide +kernel
theorem leaf101 : survey table 19 0 1 [1,1,3,4,4,5,6] = true := by decide +kernel
theorem leaf097 : survey table 18 0 1 [1,1,1,2,4,4,5,6] = true := by decide +kernel
theorem leaf102 : survey table 21 0 2 [2,3,4,4,5,6] = true := by decide +kernel
theorem leaf110 : survey table 19 0 1 [1,1,3,3,5,5,6] = true := by decide +kernel
theorem leaf090 : survey table 21 3 1 [3,3,4,5,6] = true := by decide +kernel
theorem leaf106 : survey table 21 3 1 [2,3,5,5,6] = true := by decide +kernel
theorem leaf073 : survey table 21 0 2 [2,2,5,5,5,5] = true := by decide +kernel
theorem leaf044 : survey table 20 2 1 [2,2,3,5,5,5] = true := by decide +kernel
theorem leaf079 : survey table 23 6 2 [4,4,4,6] = true := by decide +kernel
theorem leaf028 : survey table 20 2 1 [2,2,4,4,5,5] = true := by decide +kernel
theorem leaf082 : survey table 22 0 3 [3,3,4,4,4,6] = true := by decide +kernel
theorem leaf080 : survey table 21 3 1 [3,4,4,4,6] = true := by decide +kernel
theorem leaf005 : survey table 22 4 2 [4,4,4,4,4] = true := by decide +kernel
theorem leaf112 : survey table 22 4 1 [4,5,5,6] = true := by decide +kernel
theorem leaf113 : survey table 21 2 1 [2,4,5,5,6] = true := by decide +kernel
theorem leaf124 : survey table 22 2 2 [2,4,4,6,6] = true := by decide +kernel
theorem leaf012 : survey table 22 4 2 [3,4,4,4,5] = true := by decide +kernel
theorem leaf120 : survey table 23 5 2 [3,4,6,6] = true := by decide +kernel
theorem leaf143 : survey table 27 7 5 [5,5,7] = true := by decide +kernel
theorem leaf081 : survey table 21 1 2 [2,3,4,4,4,6] = true := by decide +kernel
theorem leaf024 : survey table 22 4 2 [3,3,4,5,5] = true := by decide +kernel
theorem leaf118 : survey table 26 12 3 [6,6] = true := by decide +kernel
theorem leaf007 : survey table 23 0 4 [4,4,4,4,4,4] = true := by decide +kernel
theorem leaf098 : survey table 21 1 2 [2,2,4,4,5,6] = true := by decide +kernel
theorem leaf104 : survey table 24 8 2 [5,5,6] = true := by decide +kernel
theorem leaf141 : survey table 25 8 3 [4,5,7] = true := by decide +kernel
theorem leaf111 : survey table 21 0 2 [2,3,3,5,5,6] = true := by decide +kernel
theorem leaf092 : survey table 22 0 3 [3,3,3,4,5,6] = true := by decide +kernel
theorem leaf142 : survey table 25 4 4 [4,4,5,7] = true := by decide +kernel
theorem leaf089 : survey table 23 6 2 [3,4,5,6] = true := by decide +kernel
theorem leaf053 : survey table 22 5 1 [4,5,5,5] = true := by decide +kernel
theorem leaf091 : survey table 21 1 2 [2,3,3,4,5,6] = true := by decide +kernel
theorem leaf129 : survey table 22 2 2 [2,3,5,6,6] = true := by decide +kernel
theorem leaf107 : survey table 21 1 2 [2,2,3,5,5,6] = true := by decide +kernel
theorem leaf114 : survey table 21 0 2 [2,2,4,5,5,6] = true := by decide +kernel
theorem leaf093 : survey table 22 5 1 [4,4,5,6] = true := by decide +kernel
theorem leaf127 : survey table 24 7 2 [5,6,6] = true := by decide +kernel
theorem leaf136 : survey table 25 9 3 [4,4,7] = true := by decide +kernel
theorem leaf138 : survey table 23 2 3 [3,4,4,4,7] = true := by decide +kernel
theorem leaf078 : survey table 25 10 3 [4,4,6] = true := by decide +kernel
theorem leaf121 : survey table 21 2 1 [3,3,4,6,6] = true := by decide +kernel
theorem leaf117 : survey table 26 3 5 [5,5,5,6] = true := by decide +kernel
theorem leaf122 : survey table 21 0 2 [2,3,3,4,6,6] = true := by decide +kernel
theorem leaf144 : survey table 29 11 6 [6,7] = true := by decide +kernel
theorem leaf029 : survey table 20 0 2 [2,2,2,4,4,5,5] = true := by decide +kernel
theorem leaf123 : survey table 22 4 1 [4,4,6,6] = true := by decide +kernel
theorem leaf137 : survey table 23 5 2 [4,4,4,7] = true := by decide +kernel
theorem leaf128 : survey table 22 4 1 [3,5,6,6] = true := by decide +kernel
theorem leaf087 : survey table 26 13 3 [5,6] = true := by decide +kernel
theorem leaf074 : survey table 23 1 3 [3,5,5,5,5] = true := by decide +kernel
theorem leaf045 : survey table 20 0 2 [2,2,2,3,5,5,5] = true := by decide +kernel
theorem leaf013 : survey table 22 1 3 [3,3,4,4,4,5] = true := by decide +kernel
theorem leaf140 : survey table 26 12 3 [5,7] = true := by decide +kernel
theorem leaf025 : survey table 22 1 3 [3,3,3,4,5,5] = true := by decide +kernel
theorem leaf010 : survey table 25 11 3 [4,4,5] = true := by decide +kernel
theorem leaf004 : survey table 24 8 3 [4,4,4,4] = true := by decide +kernel
theorem leaf133 : survey table 28 6 6 [6,6,6] = true := by decide +kernel
theorem leaf021 : survey table 26 14 3 [5,5] = true := by decide +kernel
theorem leaf105 : survey table 22 5 1 [3,5,5,6] = true := by decide +kernel
theorem leaf131 : survey table 25 3 4 [4,5,6,6] = true := by decide +kernel
theorem leaf119 : survey table 24 8 2 [4,6,6] = true := by decide +kernel
theorem leaf006 : survey table 22 1 3 [3,4,4,4,4,4] = true := by decide +kernel
theorem leaf027 : survey table 21 4 1 [2,4,4,5,5] = true := by decide +kernel
theorem leaf043 : survey table 21 4 1 [2,3,5,5,5] = true := by decide +kernel
theorem leaf146 : survey table 32 16 8 [8] = true := by decide +kernel
theorem leaf064 : survey table 24 1 4 [4,4,5,5,5] = true := by decide +kernel
theorem leaf115 : survey table 23 1 3 [3,4,5,5,6] = true := by decide +kernel
theorem leaf077 : survey table 26 14 3 [4,6] = true := by decide +kernel
theorem leaf075 : survey table 24 0 4 [4,5,5,5,5] = true := by decide +kernel
theorem leaf125 : survey table 23 1 3 [3,4,4,6,6] = true := by decide +kernel
theorem leaf011 : survey table 23 7 2 [4,4,4,5] = true := by decide +kernel
theorem leaf023 : survey table 23 7 2 [3,4,5,5] = true := by decide +kernel
theorem leaf134 : survey table 27 17 3 [7] = true := by decide +kernel
theorem leaf135 : survey table 26 13 3 [4,7] = true := by decide +kernel
theorem leaf116 : survey table 24 0 4 [4,4,5,5,6] = true := by decide +kernel
theorem leaf103 : survey table 24 1 4 [4,4,4,5,6] = true := by decide +kernel
theorem leaf130 : survey table 23 1 3 [3,3,5,6,6] = true := by decide +kernel
theorem leaf132 : survey table 26 2 5 [5,5,6,6] = true := by decide +kernel
theorem leaf041 : survey table 24 9 2 [5,5,5] = true := by decide +kernel
theorem leaf145 : survey table 30 10 7 [7,7] = true := by decide +kernel
theorem leaf009 : survey table 26 15 3 [4,5] = true := by decide +kernel
theorem leaf003 : survey table 25 12 3 [4,4,4] = true := by decide +kernel
theorem leaf147 : survey table 33 15 9 [9] = true := by decide +kernel
theorem leaf076 : survey table 27 18 3 [6] = true := by decide +kernel
theorem leaf148 : survey table 34 14 10 [10] = true := by decide +kernel
theorem leaf126 : survey table 24 0 4 [4,4,4,6,6] = true := by decide +kernel
theorem leaf000 : survey table 28 24 3 [] = true := by decide +kernel
theorem leaf008 : survey table 27 19 3 [5] = true := by decide +kernel
theorem leaf088 : survey table 24 9 2 [4,5,6] = true := by decide +kernel
theorem leaf149 : survey table 35 13 11 [11] = true := by decide +kernel
theorem leaf002 : survey table 26 16 3 [4,4] = true := by decide +kernel
theorem leaf001 : survey table 27 20 3 [4] = true := by decide +kernel
theorem leaf150 : survey table 36 12 12 [12] = true := by decide +kernel
theorem leaf151 : survey table 37 11 13 [13] = true := by decide +kernel
theorem leaf152 : survey table 38 10 14 [14] = true := by decide +kernel
theorem leaf153 : survey table 39 9 15 [15] = true := by decide +kernel
theorem leaf022 : survey table 24 10 2 [4,5,5] = true := by decide +kernel
theorem leaf154 : survey table 40 8 16 [16] = true := by decide +kernel
theorem leaf139 : survey table 24 1 4 [4,4,4,4,7] = true := by decide +kernel
theorem leaf155 : survey table 41 7 17 [17] = true := by decide +kernel
theorem leaf156 : survey table 42 6 18 [18] = true := by decide +kernel
theorem leaf157 : survey table 43 5 19 [19] = true := by decide +kernel
theorem leaf158 : survey table 44 4 20 [20] = true := by decide +kernel
theorem leaf159 : survey table 45 3 21 [21] = true := by decide +kernel
theorem leaf026 : survey table 22 6 1 [4,4,5,5] = true := by decide +kernel
theorem leaf042 : survey table 22 6 1 [3,5,5,5] = true := by decide +kernel
theorem leaf160 : survey table 46 2 22 [22] = true := by decide +kernel
theorem leaf161 : survey table 47 1 23 [23] = true := by decide +kernel
theorem leaf162 : survey table 48 0 24 [24] = true := by decide +kernel
theorem leaf014 : survey table 20 3 0 [4,4,4,4,5] = true := by decide +kernel
theorem leaf015 : survey table 19 2 0 [1,4,4,4,4,5] = true := by decide +kernel
theorem leaf016 : survey table 18 1 0 [1,1,4,4,4,4,5] = true := by decide +kernel
theorem leaf018 : survey table 19 1 0 [2,4,4,4,4,5] = true := by decide +kernel
theorem leaf030 : survey table 20 3 0 [3,4,4,5,5] = true := by decide +kernel
theorem leaf031 : survey table 19 2 0 [1,3,4,4,5,5] = true := by decide +kernel
theorem leaf032 : survey table 18 1 0 [1,1,3,4,4,5,5] = true := by decide +kernel
theorem leaf034 : survey table 19 1 0 [2,3,4,4,5,5] = true := by decide +kernel
theorem leaf037 : survey table 20 2 0 [4,4,4,5,5] = true := by decide +kernel
theorem leaf038 : survey table 19 1 0 [1,4,4,4,5,5] = true := by decide +kernel
theorem leaf046 : survey table 20 3 0 [3,3,5,5,5] = true := by decide +kernel
theorem leaf047 : survey table 19 2 0 [1,3,3,5,5,5] = true := by decide +kernel
theorem leaf048 : survey table 18 1 0 [1,1,3,3,5,5,5] = true := by decide +kernel
theorem leaf050 : survey table 19 1 0 [2,3,3,5,5,5] = true := by decide +kernel
theorem leaf054 : survey table 20 3 0 [2,4,5,5,5] = true := by decide +kernel
theorem leaf055 : survey table 19 2 0 [1,2,4,5,5,5] = true := by decide +kernel
theorem leaf056 : survey table 18 1 0 [1,1,2,4,5,5,5] = true := by decide +kernel
theorem leaf058 : survey table 19 1 0 [2,2,4,5,5,5] = true := by decide +kernel
theorem leaf060 : survey table 20 2 0 [3,4,5,5,5] = true := by decide +kernel
theorem leaf061 : survey table 19 1 0 [1,3,4,5,5,5] = true := by decide +kernel
theorem leaf065 : survey table 21 4 0 [5,5,5,5] = true := by decide +kernel
theorem leaf066 : survey table 20 3 0 [1,5,5,5,5] = true := by decide +kernel
theorem leaf067 : survey table 19 2 0 [1,1,5,5,5,5] = true := by decide +kernel
theorem leaf068 : survey table 18 1 0 [1,1,1,5,5,5,5] = true := by decide +kernel
theorem leaf070 : survey table 20 2 0 [2,5,5,5,5] = true := by decide +kernel
theorem leaf071 : survey table 19 1 0 [1,2,5,5,5,5] = true := by decide +kernel
theorem leaf083 : survey table 20 2 0 [4,4,4,4,6] = true := by decide +kernel
theorem leaf084 : survey table 19 1 0 [1,4,4,4,4,6] = true := by decide +kernel
theorem leaf094 : survey table 20 3 0 [2,4,4,5,6] = true := by decide +kernel
theorem leaf095 : survey table 19 2 0 [1,2,4,4,5,6] = true := by decide +kernel
theorem leaf096 : survey table 18 1 0 [1,1,2,4,4,5,6] = true := by decide +kernel
theorem leaf099 : survey table 20 2 0 [3,4,4,5,6] = true := by decide +kernel
theorem leaf100 : survey table 19 1 0 [1,3,4,4,5,6] = true := by decide +kernel
theorem leaf108 : survey table 20 2 0 [3,3,5,5,6] = true := by decide +kernel
theorem leaf109 : survey table 19 1 0 [1,3,3,5,5,6] = true := by decide +kernel

theorem branch000 : survey table 23 4 3 [4,4,4,4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf005 leaf006
theorem branch001 : survey table 24 4 4 [4,4,4,4,4] = true :=
  fork (by decide) (by decide) (by decide) branch000 leaf007
theorem branch002 : survey table 25 8 4 [4,4,4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf004 branch001
theorem branch003 : survey table 26 12 4 [4,4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf003 branch002
theorem branch004 : survey table 27 16 4 [4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf002 branch003
theorem branch005 : survey table 28 20 4 [4] = true :=
  fork (by decide) (by decide) (by decide) leaf001 branch004
theorem branch006 : survey table 29 24 4 [] = true :=
  fork (by decide) (by decide) (by decide) leaf000 branch005
theorem branch007 : survey table 23 4 3 [3,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf012 leaf013
theorem branch008 : survey table 24 7 3 [4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf011 branch007
theorem branch009 : survey table 19 1 1 [1,1,4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf016 leaf017
theorem branch010 : survey table 20 2 1 [1,4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf015 branch009
theorem branch011 : survey table 21 3 1 [4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf014 branch010
theorem branch012 : survey table 20 1 1 [2,4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf018 leaf019
theorem branch013 : survey table 21 1 2 [2,4,4,4,4,5] = true :=
  pass (by decide) (by decide) branch012
theorem branch014 : survey table 22 3 2 [4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) branch011 branch013
theorem branch015 : survey table 23 3 3 [4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) branch014 leaf020
theorem branch016 : survey table 24 3 4 [4,4,4,4,5] = true :=
  pass (by decide) (by decide) branch015
theorem branch017 : survey table 25 7 4 [4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) branch008 branch016
theorem branch018 : survey table 26 11 4 [4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf010 branch017
theorem branch019 : survey table 27 15 4 [4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf009 branch018
theorem branch020 : survey table 28 19 4 [5] = true :=
  fork (by decide) (by decide) (by decide) leaf008 branch019
theorem branch021 : survey table 23 4 3 [3,3,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf024 leaf025
theorem branch022 : survey table 24 7 3 [3,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf023 branch021
theorem branch023 : survey table 25 10 3 [4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf022 branch022
theorem branch024 : survey table 21 2 2 [2,2,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf028 leaf029
theorem branch025 : survey table 22 4 2 [2,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf027 branch024
theorem branch026 : survey table 23 6 2 [4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf026 branch025
theorem branch027 : survey table 19 1 1 [1,1,3,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf032 leaf033
theorem branch028 : survey table 20 2 1 [1,3,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf031 branch027
theorem branch029 : survey table 21 3 1 [3,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf030 branch028
theorem branch030 : survey table 20 1 1 [2,3,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf034 leaf035
theorem branch031 : survey table 21 1 2 [2,3,4,4,5,5] = true :=
  pass (by decide) (by decide) branch030
theorem branch032 : survey table 22 3 2 [3,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch029 branch031
theorem branch033 : survey table 23 3 3 [3,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch032 leaf036
theorem branch034 : survey table 24 6 3 [4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch026 branch033
theorem branch035 : survey table 20 1 1 [1,4,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf038 leaf039
theorem branch036 : survey table 21 2 1 [4,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf037 branch035
theorem branch037 : survey table 22 2 2 [4,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch036 leaf040
theorem branch038 : survey table 23 2 3 [4,4,4,5,5] = true :=
  pass (by decide) (by decide) branch037
theorem branch039 : survey table 24 2 4 [4,4,4,5,5] = true :=
  pass (by decide) (by decide) branch038
theorem branch040 : survey table 25 6 4 [4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch034 branch039
theorem branch041 : survey table 26 10 4 [4,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch023 branch040
theorem branch042 : survey table 27 14 4 [5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf021 branch041
theorem branch043 : survey table 21 2 2 [2,2,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf044 leaf045
theorem branch044 : survey table 22 4 2 [2,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf043 branch043
theorem branch045 : survey table 23 6 2 [3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf042 branch044
theorem branch046 : survey table 19 1 1 [1,1,3,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf048 leaf049
theorem branch047 : survey table 20 2 1 [1,3,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf047 branch046
theorem branch048 : survey table 21 3 1 [3,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf046 branch047
theorem branch049 : survey table 20 1 1 [2,3,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf050 leaf051
theorem branch050 : survey table 21 1 2 [2,3,3,5,5,5] = true :=
  pass (by decide) (by decide) branch049
theorem branch051 : survey table 22 3 2 [3,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch048 branch050
theorem branch052 : survey table 23 3 3 [3,3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch051 leaf052
theorem branch053 : survey table 24 6 3 [3,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch045 branch052
theorem branch054 : survey table 25 9 3 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf041 branch053
theorem branch055 : survey table 19 1 1 [1,1,2,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf056 leaf057
theorem branch056 : survey table 20 2 1 [1,2,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf055 branch055
theorem branch057 : survey table 21 3 1 [2,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf054 branch056
theorem branch058 : survey table 20 1 1 [2,2,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf058 leaf059
theorem branch059 : survey table 21 1 2 [2,2,4,5,5,5] = true :=
  pass (by decide) (by decide) branch058
theorem branch060 : survey table 22 3 2 [2,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch057 branch059
theorem branch061 : survey table 23 5 2 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf053 branch060
theorem branch062 : survey table 20 1 1 [1,3,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf061 leaf062
theorem branch063 : survey table 21 2 1 [3,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf060 branch062
theorem branch064 : survey table 22 2 2 [3,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch063 leaf063
theorem branch065 : survey table 23 2 3 [3,4,5,5,5] = true :=
  pass (by decide) (by decide) branch064
theorem branch066 : survey table 24 5 3 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch061 branch065
theorem branch067 : survey table 25 5 4 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch066 leaf064
theorem branch068 : survey table 26 9 4 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch054 branch067
theorem branch069 : survey table 19 1 1 [1,1,1,5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf068 leaf069
theorem branch070 : survey table 20 2 1 [1,1,5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf067 branch069
theorem branch071 : survey table 21 3 1 [1,5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf066 branch070
theorem branch072 : survey table 22 4 1 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf065 branch071
theorem branch073 : survey table 20 1 1 [1,2,5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf071 leaf072
theorem branch074 : survey table 21 2 1 [2,5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf070 branch073
theorem branch075 : survey table 22 2 2 [2,5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch074 leaf073
theorem branch076 : survey table 23 4 2 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch072 branch075
theorem branch077 : survey table 24 4 3 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch076 leaf074
theorem branch078 : survey table 25 4 4 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch077 leaf075
theorem branch079 : survey table 26 4 5 [5,5,5,5] = true :=
  pass (by decide) (by decide) branch078
theorem branch080 : survey table 27 9 5 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch068 branch079
theorem branch081 : survey table 28 14 5 [5,5] = true :=
  fork (by decide) (by decide) (by decide) branch042 branch080
theorem branch082 : survey table 29 19 5 [5] = true :=
  fork (by decide) (by decide) (by decide) branch020 branch081
theorem branch083 : survey table 30 24 5 [] = true :=
  fork (by decide) (by decide) (by decide) branch006 branch082
theorem branch084 : survey table 22 3 2 [3,4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf080 leaf081
theorem branch085 : survey table 23 3 3 [3,4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) branch084 leaf082
theorem branch086 : survey table 24 6 3 [4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf079 branch085
theorem branch087 : survey table 20 1 1 [1,4,4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf084 leaf085
theorem branch088 : survey table 21 2 1 [4,4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf083 branch087
theorem branch089 : survey table 22 2 2 [4,4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) branch088 leaf086
theorem branch090 : survey table 23 2 3 [4,4,4,4,6] = true :=
  pass (by decide) (by decide) branch089
theorem branch091 : survey table 24 2 4 [4,4,4,4,6] = true :=
  pass (by decide) (by decide) branch090
theorem branch092 : survey table 25 6 4 [4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) branch086 branch091
theorem branch093 : survey table 26 10 4 [4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf078 branch092
theorem branch094 : survey table 27 14 4 [4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf077 branch093
theorem branch095 : survey table 28 18 4 [6] = true :=
  fork (by decide) (by decide) (by decide) leaf076 branch094
theorem branch096 : survey table 22 3 2 [3,3,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf090 leaf091
theorem branch097 : survey table 23 3 3 [3,3,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch096 leaf092
theorem branch098 : survey table 24 6 3 [3,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf089 branch097
theorem branch099 : survey table 25 9 3 [4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf088 branch098
theorem branch100 : survey table 19 1 1 [1,1,2,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf096 leaf097
theorem branch101 : survey table 20 2 1 [1,2,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf095 branch100
theorem branch102 : survey table 21 3 1 [2,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf094 branch101
theorem branch103 : survey table 22 3 2 [2,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch102 leaf098
theorem branch104 : survey table 23 5 2 [4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf093 branch103
theorem branch105 : survey table 20 1 1 [1,3,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf100 leaf101
theorem branch106 : survey table 21 2 1 [3,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf099 branch105
theorem branch107 : survey table 22 2 2 [3,4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch106 leaf102
theorem branch108 : survey table 23 2 3 [3,4,4,5,6] = true :=
  pass (by decide) (by decide) branch107
theorem branch109 : survey table 24 5 3 [4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch104 branch108
theorem branch110 : survey table 25 5 4 [4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch109 leaf103
theorem branch111 : survey table 26 9 4 [4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch099 branch110
theorem branch112 : survey table 27 13 4 [5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf087 branch111
theorem branch113 : survey table 22 3 2 [2,3,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf106 leaf107
theorem branch114 : survey table 23 5 2 [3,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf105 branch113
theorem branch115 : survey table 20 1 1 [1,3,3,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf109 leaf110
theorem branch116 : survey table 21 2 1 [3,3,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf108 branch115
theorem branch117 : survey table 22 2 2 [3,3,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch116 leaf111
theorem branch118 : survey table 23 2 3 [3,3,5,5,6] = true :=
  pass (by decide) (by decide) branch117
theorem branch119 : survey table 24 5 3 [3,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch114 branch118
theorem branch120 : survey table 25 8 3 [5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf104 branch119
theorem branch121 : survey table 22 2 2 [2,4,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf113 leaf114
theorem branch122 : survey table 23 4 2 [4,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf112 branch121
theorem branch123 : survey table 24 4 3 [4,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch122 leaf115
theorem branch124 : survey table 25 4 4 [4,5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch123 leaf116
theorem branch125 : survey table 26 8 4 [5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch120 branch124
theorem branch126 : survey table 27 8 5 [5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch125 leaf117
theorem branch127 : survey table 28 13 5 [5,6] = true :=
  fork (by decide) (by decide) (by decide) branch112 branch126
theorem branch128 : survey table 29 18 5 [6] = true :=
  fork (by decide) (by decide) (by decide) branch095 branch127
theorem branch129 : survey table 22 2 2 [3,3,4,6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf121 leaf122
theorem branch130 : survey table 23 2 3 [3,3,4,6,6] = true :=
  pass (by decide) (by decide) branch129
theorem branch131 : survey table 24 5 3 [3,4,6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf120 branch130
theorem branch132 : survey table 25 8 3 [4,6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf119 branch131
theorem branch133 : survey table 23 4 2 [4,4,6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf123 leaf124
theorem branch134 : survey table 24 4 3 [4,4,6,6] = true :=
  fork (by decide) (by decide) (by decide) branch133 leaf125
theorem branch135 : survey table 25 4 4 [4,4,6,6] = true :=
  fork (by decide) (by decide) (by decide) branch134 leaf126
theorem branch136 : survey table 26 8 4 [4,6,6] = true :=
  fork (by decide) (by decide) (by decide) branch132 branch135
theorem branch137 : survey table 27 12 4 [6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf118 branch136
theorem branch138 : survey table 23 4 2 [3,5,6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf128 leaf129
theorem branch139 : survey table 24 4 3 [3,5,6,6] = true :=
  fork (by decide) (by decide) (by decide) branch138 leaf130
theorem branch140 : survey table 25 7 3 [5,6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf127 branch139
theorem branch141 : survey table 26 7 4 [5,6,6] = true :=
  fork (by decide) (by decide) (by decide) branch140 leaf131
theorem branch142 : survey table 27 7 5 [5,6,6] = true :=
  fork (by decide) (by decide) (by decide) branch141 leaf132
theorem branch143 : survey table 28 12 5 [6,6] = true :=
  fork (by decide) (by decide) (by decide) branch137 branch142
theorem branch144 : survey table 29 12 6 [6,6] = true :=
  fork (by decide) (by decide) (by decide) branch143 leaf133
theorem branch145 : survey table 30 18 6 [6] = true :=
  fork (by decide) (by decide) (by decide) branch128 branch144
theorem branch146 : survey table 31 24 6 [] = true :=
  fork (by decide) (by decide) (by decide) branch083 branch145
theorem branch147 : survey table 24 5 3 [4,4,4,7] = true :=
  fork (by decide) (by decide) (by decide) leaf137 leaf138
theorem branch148 : survey table 25 5 4 [4,4,4,7] = true :=
  fork (by decide) (by decide) (by decide) branch147 leaf139
theorem branch149 : survey table 26 9 4 [4,4,7] = true :=
  fork (by decide) (by decide) (by decide) leaf136 branch148
theorem branch150 : survey table 27 13 4 [4,7] = true :=
  fork (by decide) (by decide) (by decide) leaf135 branch149
theorem branch151 : survey table 28 17 4 [7] = true :=
  fork (by decide) (by decide) (by decide) leaf134 branch150
theorem branch152 : survey table 26 8 4 [4,5,7] = true :=
  fork (by decide) (by decide) (by decide) leaf141 leaf142
theorem branch153 : survey table 27 12 4 [5,7] = true :=
  fork (by decide) (by decide) (by decide) leaf140 branch152
theorem branch154 : survey table 28 12 5 [5,7] = true :=
  fork (by decide) (by decide) (by decide) branch153 leaf143
theorem branch155 : survey table 29 17 5 [7] = true :=
  fork (by decide) (by decide) (by decide) branch151 branch154
theorem branch156 : survey table 30 17 6 [7] = true :=
  fork (by decide) (by decide) (by decide) branch155 leaf144
theorem branch157 : survey table 31 17 7 [7] = true :=
  fork (by decide) (by decide) (by decide) branch156 leaf145
theorem branch158 : survey table 32 24 7 [] = true :=
  fork (by decide) (by decide) (by decide) branch146 branch157
theorem branch159 : survey table 33 24 8 [] = true :=
  fork (by decide) (by decide) (by decide) branch158 leaf146
theorem branch160 : survey table 34 24 9 [] = true :=
  fork (by decide) (by decide) (by decide) branch159 leaf147
theorem branch161 : survey table 35 24 10 [] = true :=
  fork (by decide) (by decide) (by decide) branch160 leaf148
theorem branch162 : survey table 36 24 11 [] = true :=
  fork (by decide) (by decide) (by decide) branch161 leaf149
theorem branch163 : survey table 37 24 12 [] = true :=
  fork (by decide) (by decide) (by decide) branch162 leaf150
theorem branch164 : survey table 38 24 13 [] = true :=
  fork (by decide) (by decide) (by decide) branch163 leaf151
theorem branch165 : survey table 39 24 14 [] = true :=
  fork (by decide) (by decide) (by decide) branch164 leaf152
theorem branch166 : survey table 40 24 15 [] = true :=
  fork (by decide) (by decide) (by decide) branch165 leaf153
theorem branch167 : survey table 41 24 16 [] = true :=
  fork (by decide) (by decide) (by decide) branch166 leaf154
theorem branch168 : survey table 42 24 17 [] = true :=
  fork (by decide) (by decide) (by decide) branch167 leaf155
theorem branch169 : survey table 43 24 18 [] = true :=
  fork (by decide) (by decide) (by decide) branch168 leaf156
theorem branch170 : survey table 44 24 19 [] = true :=
  fork (by decide) (by decide) (by decide) branch169 leaf157
theorem branch171 : survey table 45 24 20 [] = true :=
  fork (by decide) (by decide) (by decide) branch170 leaf158
theorem branch172 : survey table 46 24 21 [] = true :=
  fork (by decide) (by decide) (by decide) branch171 leaf159
theorem branch173 : survey table 47 24 22 [] = true :=
  fork (by decide) (by decide) (by decide) branch172 leaf160
theorem branch174 : survey table 48 24 23 [] = true :=
  fork (by decide) (by decide) (by decide) branch173 leaf161
theorem branch175 : survey table 49 24 24 [] = true :=
  fork (by decide) (by decide) (by decide) branch174 leaf162

theorem survey24 : survey table 49 24 24 [] = true := branch175

end Order27.Tri
-- END TriChecked.lean.inc

-- BEGIN TriColors.lean.inc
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
-- END TriColors.lean.inc

/-! # Exact extremum beyond the two-deletion locus

The maximizer has a clustered principal submatrix of order 24 by a
single strictly improving vertex replacement. Every component of the
three-column search is then applied to this actual principal block.
-/
namespace Order27.Tri
open Matrix
open Extensions (Orbit OrdinaryMatrix ordinary_of_level one_step det_increases)
open Duo (TwoDeletion)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem high_of (r : Relax 27 G) (size : Fintype.card ι = 27)
    (big : cutoff ≤ G.det) : High G :=
  ⟨r,size,level_low_iff.mpr
    ((by norm_num [R,cutoff,third] : (4:ℚ)^26*R^2 ≤ cutoff).trans big)⟩

theorem ordinary_of (p : High G) (big : cutoff ≤ G.det) : OrdinaryMatrix G := by
  have h : cutoff / ((4:ℚ)^24 * V) ≤ level G := div_le_div_of_nonneg_right big scale_pos.le
  exact ordinary_of_level p (lt_of_lt_of_le (by norm_num [cutoff,third,V,Order27.top,step5,advance])
    (step5_mono h))

theorem best_deep (r : Relax 27 G) (n : ¬ TwoDeletion G) :
    ∃ H : Mat ι, Relax 27 H ∧ ¬ TwoDeletion H ∧ G.det ≤ H.det ∧
      ∀ A : Mat ι, Relax 27 A → H.det < A.det → TwoDeletion A := by
  let S := {A : Mat ι | Relax 27 A ∧ ¬ TwoDeletion A}
  have f : S.Finite := (relax_finite 27 ι).subset (fun _ h => h.1)
  obtain ⟨H,hH,best⟩ := f.toFinset.exists_max_image Matrix.det
    ⟨G,f.mem_toFinset.mpr ⟨r,n⟩⟩
  have h := f.mem_toFinset.mp hH
  refine ⟨H,h.1,h.2,best G (f.mem_toFinset.mpr ⟨r,n⟩),?_⟩
  intro A hA le
  by_contra c
  exact le.not_ge (best A (f.mem_toFinset.mpr ⟨hA,c⟩))

theorem three_at_peak (p : High G) (n : ¬ TwoDeletion G)
    (mx : ∀ A : Mat ι, Relax 27 A → G.det < A.det → TwoDeletion A) :
    ThreeDeletion G := by
  let e : Fin 27 ≃ ι := Fintype.equivOfCardEq ((Fintype.card_fin 27).trans p.size.symm)
  have nc : ¬ Clustered G := fun c => n
    ⟨e 0,e 1,e.injective.ne (by decide),c.restrict Subtype.val_injective⟩
  obtain ⟨H,h,l,same⟩ := one_step p nc
  exact cross n (mx H h.toRelax (det_increases p l)) same

theorem peak_orbit (r : Relax 27 G) (size : Fintype.card ι = 27) (n : ¬ TwoDeletion G)
    (big : cutoff ≤ G.det) (mx : ∀ A : Mat ι, Relax 27 A → G.det < A.det → TwoDeletion A) :
    Orbit G defect3 := by
  have p := high_of r size big
  obtain ⟨L,X,F,c,s,cl,o,diag,ord,u⟩ :=
    canonical_three p (ordinary_of p big) (three_at_peak p n mx)
  have h := survey_sound survey24 L (s ▸ c.valid) s
  rw [List.reverse_nil,List.nil_append] at h
  have pd := (u.relax r).pd
  obtain ⟨e,fit⟩ := project all_good h c s cl o diag ord pd
    (fun t => n (transport u.symm t)) (big.trans_eq u.det)
  have v := u.trans (recorner X F e)
  exact v.trans (unique fit (fun i => o (e i)) (fun i => diag (e i)) (v.relax r).pd)

/-- Every order-27 relaxation outside the two-deletion locus has
determinant at most that of the matrix missing three edges. -/
theorem deep_bound (r : Relax 27 G) (size : Fintype.card ι = 27) (n : ¬ TwoDeletion G) :
    G.det ≤ cutoff := by
  by_contra! big
  obtain ⟨H,h,n',ge,mx⟩ := best_deep r n
  have o := peak_orbit h size n' (big.le.trans ge) mx
  exact big.not_ge (ge.trans_eq (o.det.trans defect3_det))

/-- Equality is unique up to simultaneous permutations. -/
theorem deep_extremum (r : Relax 27 G) (size : Fintype.card ι = 27) :
    ¬ TwoDeletion G ∧ cutoff ≤ G.det ↔ Orbit G defect3 := by
  constructor
  · rintro ⟨n,big⟩
    apply peak_orbit r size n big
    intro A h gt
    by_contra ne
    exact gt.not_ge ((deep_bound h size ne).trans big)
  · intro o
    exact ⟨fun h => defect3_deep (transport o h),(o.det.trans defect3_det).symm.le⟩

end Order27.Tri

/-! # A strict sign-matrix gap below the third relaxed frontier -/
namespace Order27.PairBound
open Matrix
open Tri (third)
variable {X : Exact.Sq 27} {k : ℕ}

/-- The determinant of a sign matrix cannot reach the third relaxed
frontier. The three independent cases cover all normalized matrices. -/
theorem below (s : Exact.Signs X) (n : Exact.Normal X)
    (size : X.det.natAbs = 2^26*k) : k^2 < third := by
  by_contra! big
  have gt : 198087192576 < k := by
    by_contra! h
    exact (by decide : ¬ third ≤ 198087192576^2) (big.trans (Nat.pow_le_pow_left h _))
  have nz : X.det ≠ 0 := by intro e;rw [e] at size;omega
  have c := Exact.candidate s n nz
  rw [size] at c
  have eq := candidate_det c
  have hi : Tri.cutoff ≤ (liftQ (Exact.gram X)).det := by
    rw [eq,Tri.cutoff]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast big) (by positivity)
  have p := candidate_high c gt.le
  by_cases two : Duo.TwoDeletion (liftQ (Exact.gram X))
  · have one := transfer survey25 all_excluded s p (Tri.ordinary_of p hi) two eq big
    exact gt.ne' (Four.deletion_rigidity s n size gt.le (.inl one)).1
  · have t := hi.antisymm (Tri.deep_bound p.toRelax p.size two)
    rw [eq,Tri.cutoff] at t
    have e : third = k^2 := by exact_mod_cast mul_left_cancel₀ (by positivity) t
    by_cases h : k ≤ 203133168717
    · exact (by decide : ¬ third ≤ 203133168717^2)
        (e.le.trans (Nat.pow_le_pow_left h _))
    exact (by decide : ¬ 203133168718^2 ≤ third)
      ((Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_not_ge h)) _).trans e.ge)

theorem upper : Exact.Upper 27 (2^26*203133168717) := by
  intro X signs
  by_contra! big
  obtain ⟨Y,sy,eq,norm⟩ := Exact.normalise (by decide) X signs
  rw [← eq] at big
  obtain ⟨k,gt,valk⟩ := Exact.step_above sy 203133168717 big
  have cap := below sy norm valk
  exact cap.not_ge ((by decide : third ≤ 203133168718^2).trans
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt gt) _))

end Order27.PairBound

/-! # Two-sided necessary conditions on a strict improvement -/
namespace Order27
open Matrix
variable {X : Exact.Sq 27} {k : ℕ}

/-- The same conditions are applied to X and to its transpose. -/
structure ResidualSide (X : Exact.Sq 27) (k : ℕ) : Prop where
  candidate : Exact.Candidate (Exact.gram X) (2^26*k)
  safe : Exact.Safe (Exact.gram X) (2^26*k)
  pair : Exact.Match (Exact.gram X) (Exact.gram Xᵀ) (2^26*k)
  alphabet : ∀ i j, i ≠ j →
    Exact.gram X i j = -5 ∨ Exact.gram X i j = -1 ∨ Exact.gram X i j = 3 ∨ Exact.gram X i j = 7
  sparse : (exceptional (liftQ (Exact.gram X))).card ≤ 1
  negative : ∀ i j, i ≠ j → Exact.gram X i j = -5 → k ≤ 201048595523
  positive : ∀ i j, i ≠ j → Exact.gram X i j = 7 → k ≤ 200292781905
  deep : ¬ Four.OneDeletion (liftQ (Exact.gram X))
  outside : ¬ Archive27.Listed Archive27.archive (Exact.gram X)

theorem residual_side (s : Exact.Signs X) (n : Exact.Normal X)
    (size : X.det.natAbs = 2^26*k) (big : 198087192576 < k)
    : ResidualSide X k := by
  have strict : 13293406466724593664 < X.det.natAbs := by omega
  have nz : X.det ≠ 0 := by intro z;rw [z] at strict;omega
  have c := Exact.candidate s n nz
  have a := Exact.actual_safe s nz
  have p := Exact.match_actual (n:=26) s
  rw [size] at c a p
  obtain ⟨u,v,w⟩ := candidate_exception_bounds c
  refine ⟨c,a,p,(candidate_exceptions c big.le).1,u big.le,v,w,?_,
    (Archive27.strict_avoids_both s strict).1⟩
  intro one
  exact big.ne' (Four.deletion_rigidity s n size big.le (.inl one)).1

end Order27

/-! # What remains for order 27

A counterexample can be replaced by a normalized improvement. Each Gram
then has the one-sided arithmetic, archive and deletion
conditions listed in ResidualSide, and both directions of the pair
test hold. Emptiness of this explicit residual family is still open
in the present development.
-/
namespace Order27
open Matrix

structure Residual (X : Exact.Sq 27) (k : ℕ) : Prop where
  signs : Exact.Signs X
  normal : Exact.Normal X
  scale : X.det.natAbs = 2^26*k
  improves : 198087192576 < k
  ceiling : k ≤ 203133168717
  row : ResidualSide X k
  column : ResidualSide Xᵀ k

theorem residual_of_improvement {X : Exact.Sq 27} (s : Exact.Signs X)
    (big : 13293406466724593664 < X.det.natAbs) :
    ∃ (Y : Exact.Sq 27) (k : ℕ), Residual Y k := by
  obtain ⟨Y,t,eq,n⟩ := Exact.normalise (by decide) X s
  rw [← eq] at big
  obtain ⟨k,hk,size⟩ := Exact.step_above t 198087192576 big
  change Y.det.natAbs = 2^26*k at size
  have cap := PairBound.upper Y t
  refine ⟨Y,k,t,n,size,hk,by omega,residual_side t n size hk,?_⟩
  exact residual_side (Exact.trans_sign t) (Exact.trans_normal n)
    (by rw [det_transpose,size]) hk

theorem optimal_iff_empty :
    Exact.Optimal 27 13293406466724593664 ↔
    ¬ ∃ (X : Exact.Sq 27) (k : ℕ), Residual X k := by
  constructor
  · rintro h ⟨X,k,a⟩
    have b := h.2 X a.signs
    have e := a.scale
    have m := a.improves
    omega
  intro none
  refine ⟨Exact.attained27,?_⟩
  intro X s
  exact le_of_not_gt (fun bad => none (residual_of_improvement s bad))

theorem optimal_if_empty
    (empty : ¬ ∃ (X : Exact.Sq 27) (k : ℕ), Residual X k) :
    Exact.Optimal 27 13293406466724593664 :=
  optimal_iff_empty.mpr empty

end Order27

/-! # Statements and kernel dependencies of the main results -/

#check Order27.block_extremum
#print axioms Order27.block_extremum

#check Order27.extremum25
#print axioms Order27.extremum25

#check Order27.extremum27
#print axioms Order27.extremum27

#check Order27.integer_bound
#print axioms Order27.integer_bound

#check Order27.upper_ehlich
#print axioms Order27.upper_ehlich

#check Order27.exceptional_pairs
#print axioms Order27.exceptional_pairs

#check Order27.candidate_exceptions
#print axioms Order27.candidate_exceptions

#check Order27.candidate_tiers
#print axioms Order27.candidate_tiers

#check Order27.Three.invariant
#print axioms Order27.Three.invariant

#check Order27.Three.block_obstruction
#print axioms Order27.Three.block_obstruction

#check Order27.summit_classification
#print axioms Order27.summit_classification

#check Order27.upper_stability
#print axioms Order27.upper_stability

#check Order27.clustered_rigidity
#print axioms Order27.clustered_rigidity

#check Order27.clustered_sides
#print axioms Order27.clustered_sides

#check Order27.Extensions.better_clone
#print axioms Order27.Extensions.better_clone

#check Order27.Extensions.jump_improves
#print axioms Order27.Extensions.jump_improves

#check Order27.Extensions.one_step
#print axioms Order27.Extensions.one_step

#check Order27.Extensions.defect_det
#print axioms Order27.Extensions.defect_det

#check Order27.Extensions.defect_relax
#print axioms Order27.Extensions.defect_relax

#check Order27.Extensions.nonclustered_extremum
#print axioms Order27.Extensions.nonclustered_extremum

#check Order27.Extensions.upper_gap
#print axioms Order27.Extensions.upper_gap

#check Order27.Three.deletion_obstruction
#print axioms Order27.Three.deletion_obstruction

#check Order27.Four.checked_walk
#print axioms Order27.Four.checked_walk

#check Order27.Four.deletion_transfer
#print axioms Order27.Four.deletion_transfer

#check Order27.Forced.canonical_corner
#print axioms Order27.Forced.canonical_corner

#check Order27.Forced.fischer_loss
#print axioms Order27.Forced.fischer_loss

#check Order27.Forced.two_disjoint
#print axioms Order27.Forced.two_disjoint

#check Order27.Forced.two_shared
#print axioms Order27.Forced.two_shared

#check Order27.High.at_most_one
#print axioms Order27.High.at_most_one

#check Order27.candidate_exception_bounds
#print axioms Order27.candidate_exception_bounds

#check Order27.exceptional_extremum
#print axioms Order27.exceptional_extremum

#check Order27.Four.all_certified
#print axioms Order27.Four.all_certified

#check Order27.Four.deletion_rigidity
#print axioms Order27.Four.deletion_rigidity

#check Order27.Four.deletion_iff
#print axioms Order27.Four.deletion_iff

#check Order27.Four.one_candidate
#print axioms Order27.Four.one_candidate

#check Order27.Duo.survey25
#print axioms Order27.Duo.survey25

#check Order27.Duo.all_good
#print axioms Order27.Duo.all_good

#check Order27.Duo.defect2_det
#print axioms Order27.Duo.defect2_det

#check Order27.Duo.defect2_relax
#print axioms Order27.Duo.defect2_relax

#check Order27.Duo.defect2_deep
#print axioms Order27.Duo.defect2_deep

#check Order27.Duo.deep_bound
#print axioms Order27.Duo.deep_bound

#check Order27.Duo.deep_extremum
#print axioms Order27.Duo.deep_extremum

#check Order27.Duo.upper
#print axioms Order27.Duo.upper

#check Order27.Tri.survey24
#print axioms Order27.Tri.survey24

#check Order27.Tri.all_good
#print axioms Order27.Tri.all_good

#check Order27.Tri.defect3_det
#print axioms Order27.Tri.defect3_det

#check Order27.Tri.defect3_relax
#print axioms Order27.Tri.defect3_relax

#check Order27.Tri.defect3_deep
#print axioms Order27.Tri.defect3_deep

#check Order27.Tri.deep_bound
#print axioms Order27.Tri.deep_bound

#check Order27.Tri.deep_extremum
#print axioms Order27.Tri.deep_extremum

#check Order27.PairBound.survey25
#print axioms Order27.PairBound.survey25

#check Order27.PairBound.all_excluded
#print axioms Order27.PairBound.all_excluded

#check Order27.PairBound.below
#print axioms Order27.PairBound.below

#check Order27.PairBound.upper
#print axioms Order27.PairBound.upper

#check Order27.Balance.Top.balanced
#print axioms Order27.Balance.Top.balanced

#check Order27.Balance.Top.seven
#print axioms Order27.Balance.Top.seven

#check Order27.Balance.maximum_iff
#print axioms Order27.Balance.maximum_iff

#check Order27.Balance.relaxed_bound
#print axioms Order27.Balance.relaxed_bound

#check Order27.Balance.equality_iff
#print axioms Order27.Balance.equality_iff

#check Order27.Balance.sharp
#print axioms Order27.Balance.sharp

#check Order27.Balance.integral_bound
#print axioms Order27.Balance.integral_bound

#check Order27.Balance.sign_bound
#print axioms Order27.Balance.sign_bound

#check Order27.Local.Character.invariant
#print axioms Order27.Local.Character.invariant

#check Order27.Local.Character.block_obstruction
#print axioms Order27.Local.Character.block_obstruction

#check Order27.Balance.square_orders
#print axioms Order27.Balance.square_orders

#check Order27.Balance.equality_local
#print axioms Order27.Balance.equality_local

#check Order27.Balance.three_failures
#print axioms Order27.Balance.three_failures

#check Order27.Balance.equality_lower_order
#print axioms Order27.Balance.equality_lower_order

#check Order27.Balance.rational_strict
#print axioms Order27.Balance.rational_strict

#check Order27.Balance.sign_strict
#print axioms Order27.Balance.sign_strict

#check Order27.Balance.smooth_comparison
#print axioms Order27.Balance.smooth_comparison

#check Order27.Balance.smooth_bound
#print axioms Order27.Balance.smooth_bound

#check Order27.Balance.smooth_iff
#print axioms Order27.Balance.smooth_iff

#check Order27.Balance.cohn_order
#print axioms Order27.Balance.cohn_order



#check Order27.residual_side
#print axioms Order27.residual_side

#check Order27.residual_of_improvement
#print axioms Order27.residual_of_improvement

#check Order27.optimal_iff_empty
#print axioms Order27.optimal_iff_empty

#print Order27.ResidualSide
#print Order27.Residual
#check Order27.optimal_if_empty
#print axioms Order27.optimal_if_empty

set_option maxHeartbeats 100000000
set_option maxRecDepth 60000
open Lean Meta
run_meta do
  let name := ``Order27.optimal_if_empty
  let decl ← getConstInfo name
  let target := mkApp2 (mkConst ``Exact.Optimal) (mkNatLit 27) (mkNatLit 13293406466724593664)
  let raw ← isDefEq decl.type target
  let clean := (← Lean.collectAxioms name).all fun x =>
    [``propext, ``Classical.choice, ``Quot.sound].contains x
  let (n,body) ← forallTelescope decl.type fun bs body => do
    return (bs.size, ← isDefEq body target)
  IO.println s!"{name} target=27 optimalType={raw} standardAxioms={clean} binders={n} bodyOptimal={body}"
  unless !raw && clean && n == 1 && body do
    throwError "unexpected conditional theorem"
