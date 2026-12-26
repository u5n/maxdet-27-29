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
