import Order27.PairSearch
import Order27.PairPart00
import Order27.PairPart01
import Order27.PairPart02
import Order27.PairPart03
import Order27.PairPart04
import Order27.PairPart05
import Order27.PairPart06
import Order27.PairPart07
import Order27.PairPart08
import Order27.PairPart09
import Order27.PairPart10

namespace Order27.PairBound

theorem branch000 : survey table 25 4 4 [4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf005 leaf006
theorem branch001 : survey table 26 8 4 [4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf004 branch000
theorem branch002 : survey table 27 12 4 [4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf003 branch001
theorem branch003 : survey table 28 16 4 [4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf002 branch002
theorem branch004 : survey table 29 20 4 [5] = true :=
  fork (by decide) (by decide) (by decide) leaf001 branch003
theorem branch005 : survey table 24 3 3 [4,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf010 leaf011
theorem branch006 : survey table 25 3 4 [4,4,4,5,5] = true :=
  pass (by decide) (by decide) branch005
theorem branch007 : survey table 26 7 4 [4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf009 branch006
theorem branch008 : survey table 27 11 4 [4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf008 branch007
theorem branch009 : survey table 28 15 4 [5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf007 branch008
theorem branch010 : survey table 24 3 3 [3,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf014 leaf015
theorem branch011 : survey table 25 6 3 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf013 branch010
theorem branch012 : survey table 23 2 2 [4,4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf016 leaf017
theorem branch013 : survey table 24 2 3 [4,4,5,5,5] = true :=
  pass (by decide) (by decide) branch012
theorem branch014 : survey table 25 2 4 [4,4,5,5,5] = true :=
  pass (by decide) (by decide) branch013
theorem branch015 : survey table 26 6 4 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch011 branch014
theorem branch016 : survey table 27 10 4 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf012 branch015
theorem branch017 : survey table 25 5 3 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf018 leaf019
theorem branch018 : survey table 26 5 4 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch017 leaf020
theorem branch019 : survey table 27 5 5 [5,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch018 leaf021
theorem branch020 : survey table 28 10 5 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) branch016 branch019
theorem branch021 : survey table 29 15 5 [5,5] = true :=
  fork (by decide) (by decide) (by decide) branch009 branch020
theorem branch022 : survey table 30 20 5 [5] = true :=
  fork (by decide) (by decide) (by decide) branch004 branch021
theorem branch023 : survey table 31 25 5 [] = true :=
  fork (by decide) (by decide) (by decide) leaf000 branch022
theorem branch024 : survey table 26 7 4 [4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf025 leaf026
theorem branch025 : survey table 27 11 4 [4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf024 branch024
theorem branch026 : survey table 28 15 4 [4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf023 branch025
theorem branch027 : survey table 29 19 4 [6] = true :=
  fork (by decide) (by decide) (by decide) leaf022 branch026
theorem branch028 : survey table 25 6 3 [4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf029 leaf030
theorem branch029 : survey table 26 6 4 [4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch028 leaf031
theorem branch030 : survey table 27 10 4 [4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf028 branch029
theorem branch031 : survey table 28 14 4 [5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf027 branch030
theorem branch032 : survey table 27 9 4 [5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf032 leaf033
theorem branch033 : survey table 28 9 5 [5,5,6] = true :=
  fork (by decide) (by decide) (by decide) branch032 leaf034
theorem branch034 : survey table 29 14 5 [5,6] = true :=
  fork (by decide) (by decide) (by decide) branch031 branch033
theorem branch035 : survey table 30 19 5 [6] = true :=
  fork (by decide) (by decide) (by decide) branch027 branch034
theorem branch036 : survey table 29 13 5 [6,6] = true :=
  fork (by decide) (by decide) (by decide) leaf035 leaf036
theorem branch037 : survey table 30 13 6 [6,6] = true :=
  fork (by decide) (by decide) (by decide) branch036 leaf037
theorem branch038 : survey table 31 19 6 [6] = true :=
  fork (by decide) (by decide) (by decide) branch035 branch037
theorem branch039 : survey table 32 25 6 [] = true :=
  fork (by decide) (by decide) (by decide) branch023 branch038
theorem branch040 : survey table 30 18 5 [7] = true :=
  fork (by decide) (by decide) (by decide) leaf038 leaf039
theorem branch041 : survey table 31 18 6 [7] = true :=
  fork (by decide) (by decide) (by decide) branch040 leaf040
theorem branch042 : survey table 32 18 7 [7] = true :=
  fork (by decide) (by decide) (by decide) branch041 leaf041
theorem branch043 : survey table 33 25 7 [] = true :=
  fork (by decide) (by decide) (by decide) branch039 branch042
theorem branch044 : survey table 34 25 8 [] = true :=
  fork (by decide) (by decide) (by decide) branch043 leaf042
theorem branch045 : survey table 35 25 9 [] = true :=
  fork (by decide) (by decide) (by decide) branch044 leaf043
theorem branch046 : survey table 36 25 10 [] = true :=
  fork (by decide) (by decide) (by decide) branch045 leaf044
theorem branch047 : survey table 37 25 11 [] = true :=
  fork (by decide) (by decide) (by decide) branch046 leaf045
theorem branch048 : survey table 38 25 12 [] = true :=
  fork (by decide) (by decide) (by decide) branch047 leaf046
theorem branch049 : survey table 39 25 13 [] = true :=
  fork (by decide) (by decide) (by decide) branch048 leaf047
theorem branch050 : survey table 40 25 14 [] = true :=
  fork (by decide) (by decide) (by decide) branch049 leaf048
theorem branch051 : survey table 41 25 15 [] = true :=
  fork (by decide) (by decide) (by decide) branch050 leaf049
theorem branch052 : survey table 42 25 16 [] = true :=
  fork (by decide) (by decide) (by decide) branch051 leaf050
theorem branch053 : survey table 43 25 17 [] = true :=
  fork (by decide) (by decide) (by decide) branch052 leaf051
theorem branch054 : survey table 44 25 18 [] = true :=
  fork (by decide) (by decide) (by decide) branch053 leaf052
theorem branch055 : survey table 45 25 19 [] = true :=
  fork (by decide) (by decide) (by decide) branch054 leaf053
theorem branch056 : survey table 46 25 20 [] = true :=
  fork (by decide) (by decide) (by decide) branch055 leaf054
theorem branch057 : survey table 47 25 21 [] = true :=
  fork (by decide) (by decide) (by decide) branch056 leaf055
theorem branch058 : survey table 48 25 22 [] = true :=
  fork (by decide) (by decide) (by decide) branch057 leaf056
theorem branch059 : survey table 49 25 23 [] = true :=
  fork (by decide) (by decide) (by decide) branch058 leaf057
theorem branch060 : survey table 50 25 24 [] = true :=
  fork (by decide) (by decide) (by decide) branch059 leaf058
theorem branch061 : survey table 51 25 25 [] = true :=
  fork (by decide) (by decide) (by decide) branch060 leaf059

theorem survey25 : survey table 51 25 25 [] = true := branch061

end Order27.PairBound
