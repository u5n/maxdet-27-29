import Order27.Walk00
import Order27.Walk01
import Order27.Walk02
import Order27.Walk03
import Order27.Walk04
import Order27.Walk05
import Order27.Walk06
import Order27.Walk07
import Order27.Walk08
import Order27.Walk09
import Order27.Walk10
import Order27.Walk11
import Order27.Walk12
import Order27.Walk13
import Order27.Walk14
import Order27.Walk15
import Order27.Walk16
import Order27.Walk17
import Order27.Walk18
import Order27.Walk19
import Order27.Walk20
import Order27.Walk21
import Order27.Walk22
import Order27.Walk23
import Order27.Walk24
import Order27.Walk25
import Order27.Walk26
import Order27.Walk27
import Order27.Walk28
import Order27.Walk29
import Order27.Walk30

namespace Order27.Four

theorem node000 : walk 30 22 4 [4] = true :=
  splitWalk (by decide) (by decide) (by decide) branch001 branch002
theorem node001 : walk 31 26 4 [] = true :=
  splitWalk (by decide) (by decide) (by decide) branch000 node000
theorem node002 : walk 26 10 3 [3,4,4,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch006 branch007
theorem node003 : walk 27 13 3 [4,4,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch005 node002
theorem node004 : walk 27 9 4 [4,4,4,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch008 branch009
theorem node005 : walk 28 13 4 [4,4,5] = true :=
  splitWalk (by decide) (by decide) (by decide) node003 node004
theorem node006 : walk 29 17 4 [4,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch004 node005
theorem node007 : walk 30 21 4 [5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch003 node006
theorem node008 : walk 25 6 3 [3,3,4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch013 branch014
theorem node009 : walk 26 9 3 [3,4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch012 node008
theorem node010 : walk 27 12 3 [4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch011 node009
theorem node011 : walk 25 5 3 [3,4,4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch016 branch017
theorem node012 : walk 26 8 3 [4,4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch015 node011
theorem node013 : walk 27 8 4 [4,4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) node012 branch018
theorem node014 : walk 28 12 4 [4,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) node010 node013
theorem node015 : walk 29 16 4 [5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch010 node014
theorem node016 : walk 27 7 4 [4,5,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch020 branch021
theorem node017 : walk 28 11 4 [5,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) branch019 node016
theorem node018 : walk 29 11 5 [5,5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) node017 branch022
theorem node019 : walk 30 16 5 [5,5] = true :=
  splitWalk (by decide) (by decide) (by decide) node015 node018
theorem node020 : walk 31 21 5 [5] = true :=
  splitWalk (by decide) (by decide) (by decide) node007 node019
theorem node021 : walk 32 26 5 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node001 node020
theorem node022 : walk 28 12 4 [4,4,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch025 branch026
theorem node023 : walk 29 16 4 [4,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch024 node022
theorem node024 : walk 30 20 4 [6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch023 node023
theorem node025 : walk 25 6 3 [3,3,3,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch030 branch031
theorem node026 : walk 26 9 3 [3,3,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch029 node025
theorem node027 : walk 27 12 3 [3,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch028 node026
theorem node028 : walk 28 15 3 [5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch027 node027
theorem node029 : walk 25 5 3 [3,3,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch034 branch035
theorem node030 : walk 26 8 3 [3,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch033 node029
theorem node031 : walk 27 11 3 [4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch032 node030
theorem node032 : walk 23 2 2 [2,3,4,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch038 branch039
theorem node033 : walk 24 4 2 [3,4,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch037 node032
theorem node034 : walk 25 4 3 [3,4,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node033 branch040
theorem node035 : walk 26 7 3 [4,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch036 node034
theorem node036 : walk 27 7 4 [4,4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node035 branch041
theorem node037 : walk 28 11 4 [4,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node031 node036
theorem node038 : walk 29 15 4 [5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node028 node037
theorem node039 : walk 26 7 3 [3,5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch043 branch044
theorem node040 : walk 27 10 3 [5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch042 node039
theorem node041 : walk 25 3 3 [3,4,5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch046 branch047
theorem node042 : walk 26 6 3 [4,5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch045 node041
theorem node043 : walk 27 6 4 [4,5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node042 branch048
theorem node044 : walk 28 10 4 [5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node040 node043
theorem node045 : walk 29 10 5 [5,5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node044 branch049
theorem node046 : walk 30 15 5 [5,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node038 node045
theorem node047 : walk 31 20 5 [6] = true :=
  splitWalk (by decide) (by decide) (by decide) node024 node046
theorem node048 : walk 28 14 3 [6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch050 branch051
theorem node049 : walk 26 7 3 [3,4,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch053 branch054
theorem node050 : walk 27 10 3 [4,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch052 node049
theorem node051 : walk 28 10 4 [4,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node050 branch055
theorem node052 : walk 29 14 4 [6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node048 node051
theorem node053 : walk 27 9 3 [5,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch056 branch057
theorem node054 : walk 27 5 4 [4,5,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) branch058 branch059
theorem node055 : walk 28 9 4 [5,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node053 node054
theorem node056 : walk 29 9 5 [5,6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node055 branch060
theorem node057 : walk 30 14 5 [6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node052 node056
theorem node058 : walk 31 14 6 [6,6] = true :=
  splitWalk (by decide) (by decide) (by decide) node057 branch061
theorem node059 : walk 32 20 6 [6] = true :=
  splitWalk (by decide) (by decide) (by decide) node047 node058
theorem node060 : walk 33 26 6 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node021 node059
theorem node061 : walk 27 12 3 [3,4,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch064 branch065
theorem node062 : walk 28 15 3 [4,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch063 node061
theorem node063 : walk 28 11 4 [4,4,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch066 branch067
theorem node064 : walk 29 15 4 [4,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node062 node063
theorem node065 : walk 30 19 4 [7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch062 node064
theorem node066 : walk 26 8 3 [3,3,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch070 branch071
theorem node067 : walk 27 11 3 [3,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch069 node066
theorem node068 : walk 28 14 3 [5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch068 node067
theorem node069 : walk 26 7 3 [3,4,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch073 branch074
theorem node070 : walk 27 10 3 [4,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch072 node069
theorem node071 : walk 26 6 3 [4,4,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch075 branch076
theorem node072 : walk 27 6 4 [4,4,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node071 branch077
theorem node073 : walk 28 10 4 [4,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node070 node072
theorem node074 : walk 29 14 4 [5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node068 node073
theorem node075 : walk 27 9 3 [5,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch078 branch079
theorem node076 : walk 28 9 4 [5,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node075 branch080
theorem node077 : walk 29 9 5 [5,5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node076 branch081
theorem node078 : walk 30 14 5 [5,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node074 node077
theorem node079 : walk 31 19 5 [7] = true :=
  splitWalk (by decide) (by decide) (by decide) node065 node078
theorem node080 : walk 28 13 3 [6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch082 branch083
theorem node081 : walk 26 6 3 [3,4,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch085 branch086
theorem node082 : walk 27 9 3 [4,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch084 node081
theorem node083 : walk 28 9 4 [4,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node082 branch087
theorem node084 : walk 29 13 4 [6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node080 node083
theorem node085 : walk 26 5 3 [3,5,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch089 branch090
theorem node086 : walk 27 8 3 [5,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch088 node085
theorem node087 : walk 28 8 4 [5,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node086 branch091
theorem node088 : walk 29 8 5 [5,6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node087 branch092
theorem node089 : walk 30 13 5 [6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node084 node088
theorem node090 : walk 31 13 6 [6,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node089 branch093
theorem node091 : walk 32 19 6 [7] = true :=
  splitWalk (by decide) (by decide) (by decide) node079 node090
theorem node092 : walk 29 12 4 [7,7] = true :=
  splitWalk (by decide) (by decide) (by decide) branch094 branch095
theorem node093 : walk 30 12 5 [7,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node092 branch096
theorem node094 : walk 31 12 6 [7,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node093 branch097
theorem node095 : walk 32 12 7 [7,7] = true :=
  splitWalk (by decide) (by decide) (by decide) node094 branch098
theorem node096 : walk 33 19 7 [7] = true :=
  splitWalk (by decide) (by decide) (by decide) node091 node095
theorem node097 : walk 34 26 7 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node060 node096
theorem node098 : walk 28 10 4 [4,4,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch101 branch102
theorem node099 : walk 29 14 4 [4,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch100 node098
theorem node100 : walk 30 18 4 [8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch099 node099
theorem node101 : walk 28 13 3 [5,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch103 branch104
theorem node102 : walk 26 6 3 [3,4,5,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch106 branch107
theorem node103 : walk 27 9 3 [4,5,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch105 node102
theorem node104 : walk 28 9 4 [4,5,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node103 branch108
theorem node105 : walk 29 13 4 [5,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node101 node104
theorem node106 : walk 30 13 5 [5,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node105 branch109
theorem node107 : walk 31 18 5 [8] = true :=
  splitWalk (by decide) (by decide) (by decide) node100 node106
theorem node108 : walk 29 12 4 [6,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch110 branch111
theorem node109 : walk 30 12 5 [6,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node108 branch112
theorem node110 : walk 31 12 6 [6,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node109 branch113
theorem node111 : walk 32 18 6 [8] = true :=
  splitWalk (by decide) (by decide) (by decide) node107 node110
theorem node112 : walk 30 11 5 [7,8] = true :=
  splitWalk (by decide) (by decide) (by decide) branch114 branch115
theorem node113 : walk 31 11 6 [7,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node112 branch116
theorem node114 : walk 32 11 7 [7,8] = true :=
  splitWalk (by decide) (by decide) (by decide) node113 branch117
theorem node115 : walk 33 18 7 [8] = true :=
  splitWalk (by decide) (by decide) (by decide) node111 node114
theorem node116 : walk 34 18 8 [8] = true :=
  splitWalk (by decide) (by decide) (by decide) node115 branch118
theorem node117 : walk 35 26 8 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node097 node116
theorem node118 : walk 29 13 4 [4,9] = true :=
  splitWalk (by decide) (by decide) (by decide) branch120 branch121
theorem node119 : walk 30 17 4 [9] = true :=
  splitWalk (by decide) (by decide) (by decide) branch119 node118
theorem node120 : walk 29 12 4 [5,9] = true :=
  splitWalk (by decide) (by decide) (by decide) branch122 branch123
theorem node121 : walk 30 12 5 [5,9] = true :=
  splitWalk (by decide) (by decide) (by decide) node120 branch124
theorem node122 : walk 31 17 5 [9] = true :=
  splitWalk (by decide) (by decide) (by decide) node119 node121
theorem node123 : walk 32 17 6 [9] = true :=
  splitWalk (by decide) (by decide) (by decide) node122 branch125
theorem node124 : walk 33 17 7 [9] = true :=
  splitWalk (by decide) (by decide) (by decide) node123 branch126
theorem node125 : walk 34 17 8 [9] = true :=
  splitWalk (by decide) (by decide) (by decide) node124 branch127
theorem node126 : walk 35 17 9 [9] = true :=
  splitWalk (by decide) (by decide) (by decide) node125 branch128
theorem node127 : walk 36 26 9 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node117 node126
theorem node128 : walk 31 16 5 [10] = true :=
  splitWalk (by decide) (by decide) (by decide) branch129 branch130
theorem node129 : walk 32 16 6 [10] = true :=
  splitWalk (by decide) (by decide) (by decide) node128 branch131
theorem node130 : walk 33 16 7 [10] = true :=
  splitWalk (by decide) (by decide) (by decide) node129 branch132
theorem node131 : walk 34 16 8 [10] = true :=
  splitWalk (by decide) (by decide) (by decide) node130 branch133
theorem node132 : walk 35 16 9 [10] = true :=
  splitWalk (by decide) (by decide) (by decide) node131 branch134
theorem node133 : walk 36 16 10 [10] = true :=
  splitWalk (by decide) (by decide) (by decide) node132 branch135
theorem node134 : walk 37 26 10 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node127 node133
theorem node135 : walk 38 26 11 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node134 branch136
theorem node136 : walk 39 26 12 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node135 branch137
theorem node137 : walk 40 26 13 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node136 branch138
theorem node138 : walk 41 26 14 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node137 branch139
theorem node139 : walk 42 26 15 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node138 branch140
theorem node140 : walk 43 26 16 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node139 branch141
theorem node141 : walk 44 26 17 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node140 branch142
theorem node142 : walk 45 26 18 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node141 branch143
theorem node143 : walk 46 26 19 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node142 branch144
theorem node144 : walk 47 26 20 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node143 branch145
theorem node145 : walk 48 26 21 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node144 branch146
theorem node146 : walk 49 26 22 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node145 branch147
theorem node147 : walk 50 26 23 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node146 branch148
theorem node148 : walk 51 26 24 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node147 branch149
theorem node149 : walk 52 26 25 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node148 branch150
theorem node150 : walk 53 26 26 [] = true :=
  splitWalk (by decide) (by decide) (by decide) node149 branch151

theorem checked_walk : walk 53 26 26 [] = true := node150

end Order27.Four
