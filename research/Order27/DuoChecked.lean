import Order27.DuoPart00
import Order27.DuoPart01
import Order27.DuoPart02
import Order27.DuoPart03
import Order27.DuoPart04
import Order27.DuoPart05
import Order27.DuoPart06
import Order27.DuoPart07
import Order27.DuoPart08
import Order27.DuoPart09

namespace Order27.Duo

theorem join000 : survey table 26 9 4 [4,4,4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf004 leaf005
theorem join001 : survey table 27 13 4 [4,4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf003 join000
theorem join002 : survey table 28 17 4 [4,4] = true :=
  fork (by decide) (by decide) (by decide) leaf002 join001
theorem join003 : survey table 29 21 4 [4] = true :=
  fork (by decide) (by decide) (by decide) leaf001 join002
theorem join004 : survey table 30 25 4 [] = true :=
  fork (by decide) (by decide) (by decide) leaf000 join003
theorem join005 : survey table 25 4 4 [4,4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf010 leaf011
theorem join006 : survey table 26 8 4 [4,4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf009 join005
theorem join007 : survey table 27 12 4 [4,4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf008 join006
theorem join008 : survey table 28 16 4 [4,5] = true :=
  fork (by decide) (by decide) (by decide) leaf007 join007
theorem join009 : survey table 29 20 4 [5] = true :=
  fork (by decide) (by decide) (by decide) leaf006 join008
theorem join010 : survey table 24 3 3 [4,4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf015 leaf016
theorem join011 : survey table 25 3 4 [4,4,4,5,5] = true :=
  pass (by decide) (by decide) join010
theorem join012 : survey table 26 7 4 [4,4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf014 join011
theorem join013 : survey table 27 11 4 [4,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf013 join012
theorem join014 : survey table 28 15 4 [5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf012 join013
theorem join015 : survey table 25 6 3 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf018 leaf019
theorem join016 : survey table 26 6 4 [4,5,5,5] = true :=
  fork (by decide) (by decide) (by decide) join015 leaf020
theorem join017 : survey table 27 10 4 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) leaf017 join016
theorem join018 : survey table 28 10 5 [5,5,5] = true :=
  fork (by decide) (by decide) (by decide) join017 leaf021
theorem join019 : survey table 29 15 5 [5,5] = true :=
  fork (by decide) (by decide) (by decide) join014 join018
theorem join020 : survey table 30 20 5 [5] = true :=
  fork (by decide) (by decide) (by decide) join009 join019
theorem join021 : survey table 31 25 5 [] = true :=
  fork (by decide) (by decide) (by decide) join004 join020
theorem join022 : survey table 26 7 4 [4,4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf025 leaf026
theorem join023 : survey table 27 11 4 [4,4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf024 join022
theorem join024 : survey table 28 15 4 [4,6] = true :=
  fork (by decide) (by decide) (by decide) leaf023 join023
theorem join025 : survey table 29 19 4 [6] = true :=
  fork (by decide) (by decide) (by decide) leaf022 join024
theorem join026 : survey table 26 6 4 [4,4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf029 leaf030
theorem join027 : survey table 27 10 4 [4,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf028 join026
theorem join028 : survey table 28 14 4 [5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf027 join027
theorem join029 : survey table 28 9 5 [5,5,6] = true :=
  fork (by decide) (by decide) (by decide) leaf031 leaf032
theorem join030 : survey table 29 14 5 [5,6] = true :=
  fork (by decide) (by decide) (by decide) join028 join029
theorem join031 : survey table 30 19 5 [6] = true :=
  fork (by decide) (by decide) (by decide) join025 join030
theorem join032 : survey table 31 19 6 [6] = true :=
  fork (by decide) (by decide) (by decide) join031 leaf033
theorem join033 : survey table 32 25 6 [] = true :=
  fork (by decide) (by decide) (by decide) join021 join032
theorem join034 : survey table 30 18 5 [7] = true :=
  fork (by decide) (by decide) (by decide) leaf034 leaf035
theorem join035 : survey table 31 18 6 [7] = true :=
  fork (by decide) (by decide) (by decide) join034 leaf036
theorem join036 : survey table 32 18 7 [7] = true :=
  fork (by decide) (by decide) (by decide) join035 leaf037
theorem join037 : survey table 33 25 7 [] = true :=
  fork (by decide) (by decide) (by decide) join033 join036
theorem join038 : survey table 34 25 8 [] = true :=
  fork (by decide) (by decide) (by decide) join037 leaf038
theorem join039 : survey table 35 25 9 [] = true :=
  fork (by decide) (by decide) (by decide) join038 leaf039
theorem join040 : survey table 36 25 10 [] = true :=
  fork (by decide) (by decide) (by decide) join039 leaf040
theorem join041 : survey table 37 25 11 [] = true :=
  fork (by decide) (by decide) (by decide) join040 leaf041
theorem join042 : survey table 38 25 12 [] = true :=
  fork (by decide) (by decide) (by decide) join041 leaf042
theorem join043 : survey table 39 25 13 [] = true :=
  fork (by decide) (by decide) (by decide) join042 leaf043
theorem join044 : survey table 40 25 14 [] = true :=
  fork (by decide) (by decide) (by decide) join043 leaf044
theorem join045 : survey table 41 25 15 [] = true :=
  fork (by decide) (by decide) (by decide) join044 leaf045
theorem join046 : survey table 42 25 16 [] = true :=
  fork (by decide) (by decide) (by decide) join045 leaf046
theorem join047 : survey table 43 25 17 [] = true :=
  fork (by decide) (by decide) (by decide) join046 leaf047
theorem join048 : survey table 44 25 18 [] = true :=
  fork (by decide) (by decide) (by decide) join047 leaf048
theorem join049 : survey table 45 25 19 [] = true :=
  fork (by decide) (by decide) (by decide) join048 leaf049
theorem join050 : survey table 46 25 20 [] = true :=
  fork (by decide) (by decide) (by decide) join049 leaf050
theorem join051 : survey table 47 25 21 [] = true :=
  fork (by decide) (by decide) (by decide) join050 leaf051
theorem join052 : survey table 48 25 22 [] = true :=
  fork (by decide) (by decide) (by decide) join051 leaf052
theorem join053 : survey table 49 25 23 [] = true :=
  fork (by decide) (by decide) (by decide) join052 leaf053
theorem join054 : survey table 50 25 24 [] = true :=
  fork (by decide) (by decide) (by decide) join053 leaf054
theorem join055 : survey table 51 25 25 [] = true :=
  fork (by decide) (by decide) (by decide) join054 leaf055

theorem survey25 : survey table 51 25 25 [] = true := join055

end Order27.Duo
