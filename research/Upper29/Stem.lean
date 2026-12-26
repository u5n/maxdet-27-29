import Upper29.Tail0
import Upper29.Tail1
import Upper29.Tail2
import Upper29.Tail3
import Upper29.Steps.P088
import Upper29.Steps.P089
import Upper29.Steps.P090
import Upper29.Steps.P091
import Upper29.Steps.P092
import Upper29.Steps.P093
import Upper29.Steps.P094
import Upper29.Steps.P095
import Upper29.Steps.P096
import Upper29.Steps.P097
import Upper29.Steps.P098
import Upper29.Steps.P099
import Upper29.Steps.P100
import Upper29.Steps.P101
import Upper29.Steps.P102
import Upper29.Steps.P103
import Upper29.Steps.P104
import Upper29.Steps.P105
import Upper29.Steps.P106
import Upper29.Steps.P107
import Upper29.Steps.P108
import Upper29.Steps.P109
import Upper29.Steps.P110
import Upper29.Steps.P111
import Upper29.Steps.P112
import Upper29.Steps.P113
import Upper29.Steps.P114
import Upper29.Steps.P115
import Upper29.Steps.P116
import Upper29.Steps.P117
import Upper29.Steps.P118
import Upper29.Steps.P119
import Upper29.Steps.P120
import Upper29.Steps.P121
import Upper29.Steps.P122
import Upper29.Steps.P123
import Upper29.Steps.P124

namespace Upper29.Search
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

theorem d27_0 : Dead 27 n27_0 := by
  refine Upper29.parent (es:=steps_27_0) (p:=page_27_0) ok_27_0 ?_
  refine Closed.cons ?_ ?_
  · exact d28_0
  exact Closed.nil _

theorem d27_1 : Dead 27 n27_1 := by
  refine Upper29.parent (es:=steps_27_1) (p:=page_27_1) ok_27_1 ?_
  refine Closed.cons ?_ ?_
  · exact d28_1
  exact Closed.nil _

theorem d27_2 : Dead 27 n27_2 := by
  refine Upper29.parent (es:=steps_27_2) (p:=page_27_2) ok_27_2 ?_
  have part0 : Closed 27 steps_27_2_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_2
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    exact Closed.nil _
  have part1 : Closed 27 steps_27_2_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_3
    refine Closed.cons ?_ ?_
    · exact d28_4
    refine Closed.cons ?_ ?_
    · exact d28_5
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_3 : Dead 27 n27_3 := by
  refine Upper29.parent (es:=steps_27_3) (p:=page_27_3) ok_27_3 ?_
  refine Closed.cons ?_ ?_
  · exact d28_6
  exact Closed.nil _

theorem d27_4 : Dead 27 n27_4 := by
  refine Upper29.parent (es:=steps_27_4) (p:=page_27_4) ok_27_4 ?_
  refine Closed.cons ?_ ?_
  · exact d28_7
  refine Closed.cons ?_ ?_
  · exact d28_8
  refine Closed.cons ?_ ?_
  · exact d28_9
  exact Closed.nil _

theorem d27_5 : Dead 27 n27_5 := by
  refine Upper29.parent (es:=steps_27_5) (p:=page_27_5) ok_27_5 ?_
  refine Closed.cons ?_ ?_
  · exact d28_10
  refine Closed.cons ?_ ?_
  · exact d28_11
  refine Closed.cons ?_ ?_
  · exact d28_11
  refine Closed.cons ?_ ?_
  · exact d28_11
  refine Closed.cons ?_ ?_
  · exact d28_11
  refine Closed.cons ?_ ?_
  · exact d28_11
  refine Closed.cons ?_ ?_
  · exact d28_11
  refine Closed.cons ?_ ?_
  · exact d28_12
  refine Closed.cons ?_ ?_
  · exact d28_12
  refine Closed.cons ?_ ?_
  · exact d28_13
  exact Closed.nil _

theorem d27_6 : Dead 27 n27_6 := by
  refine Upper29.parent (es:=steps_27_6) (p:=page_27_6) ok_27_6 ?_
  have part0 : Closed 27 steps_27_6_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_14
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_15
    exact Closed.nil _
  have part1 : Closed 27 steps_27_6_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_15
    refine Closed.cons ?_ ?_
    · exact d28_16
    refine Closed.cons ?_ ?_
    · exact d28_17
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_17
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_17
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_17
    refine Closed.cons ?_ ?_
    · exact d28_18
    exact Closed.nil _
  have part2 : Closed 27 steps_27_6_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_17
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_18
    refine Closed.cons ?_ ?_
    · exact d28_19
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d27_7 : Dead 27 n27_7 := by
  refine Upper29.parent (es:=steps_27_7) (p:=page_27_7) ok_27_7 ?_
  refine Closed.cons ?_ ?_
  · exact d28_20
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_21
  refine Closed.cons ?_ ?_
  · exact d28_22
  exact Closed.nil _

theorem d27_8 : Dead 27 n27_8 := by
  refine Upper29.parent (es:=steps_27_8) (p:=page_27_8) ok_27_8 ?_
  refine Closed.cons ?_ ?_
  · exact d28_23
  refine Closed.cons ?_ ?_
  · exact d28_23
  refine Closed.cons ?_ ?_
  · exact d28_23
  refine Closed.cons ?_ ?_
  · exact d28_23
  refine Closed.cons ?_ ?_
  · exact d28_23
  refine Closed.cons ?_ ?_
  · exact d28_23
  refine Closed.cons ?_ ?_
  · exact d28_24
  exact Closed.nil _

theorem d27_9 : Dead 27 n27_9 := by
  refine Upper29.parent (es:=steps_27_9) (p:=page_27_9) ok_27_9 ?_
  refine Closed.cons ?_ ?_
  · exact d28_25
  exact Closed.nil _

theorem d27_10 : Dead 27 n27_10 := by
  refine Upper29.parent (es:=steps_27_10) (p:=page_27_10) ok_27_10 ?_
  refine Closed.cons ?_ ?_
  · exact d28_26
  refine Closed.cons ?_ ?_
  · exact d28_27
  refine Closed.cons ?_ ?_
  · exact d28_27
  refine Closed.cons ?_ ?_
  · exact d28_27
  refine Closed.cons ?_ ?_
  · exact d28_27
  refine Closed.cons ?_ ?_
  · exact d28_28
  refine Closed.cons ?_ ?_
  · exact d28_28
  refine Closed.cons ?_ ?_
  · exact d28_29
  exact Closed.nil _

theorem d27_11 : Dead 27 n27_11 := by
  refine Upper29.parent (es:=steps_27_11) (p:=page_27_11) ok_27_11 ?_
  refine Closed.cons ?_ ?_
  · exact d28_30
  refine Closed.cons ?_ ?_
  · exact d28_31
  refine Closed.cons ?_ ?_
  · exact d28_31
  refine Closed.cons ?_ ?_
  · exact d28_31
  refine Closed.cons ?_ ?_
  · exact d28_31
  exact Closed.nil _

theorem d27_12 : Dead 27 n27_12 := by
  refine Upper29.parent (es:=steps_27_12) (p:=page_27_12) ok_27_12 ?_
  refine Closed.cons ?_ ?_
  · exact d28_32
  exact Closed.nil _

theorem d27_13 : Dead 27 n27_13 := by
  refine Upper29.parent (es:=steps_27_13) (p:=page_27_13) ok_27_13 ?_
  refine Closed.cons ?_ ?_
  · exact d28_33
  exact Closed.nil _

theorem d27_14 : Dead 27 n27_14 := by
  refine Upper29.parent (es:=steps_27_14) (p:=page_27_14) ok_27_14 ?_
  refine Closed.cons ?_ ?_
  · exact d28_34
  refine Closed.cons ?_ ?_
  · exact d28_35
  refine Closed.cons ?_ ?_
  · exact d28_35
  refine Closed.cons ?_ ?_
  · exact d28_36
  refine Closed.cons ?_ ?_
  · exact d28_36
  refine Closed.cons ?_ ?_
  · exact d28_37
  exact Closed.nil _

theorem d27_15 : Dead 27 n27_15 := by
  refine Upper29.parent (es:=steps_27_15) (p:=page_27_15) ok_27_15 ?_
  refine Closed.cons ?_ ?_
  · exact d28_38
  refine Closed.cons ?_ ?_
  · exact d28_39
  refine Closed.cons ?_ ?_
  · exact d28_39
  exact Closed.nil _

theorem d27_16 : Dead 27 n27_16 := by
  refine Upper29.parent (es:=steps_27_16) (p:=page_27_16) ok_27_16 ?_
  have part0 : Closed 27 steps_27_16_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_40
    refine Closed.cons ?_ ?_
    · exact d28_41
    refine Closed.cons ?_ ?_
    · exact d28_42
    refine Closed.cons ?_ ?_
    · exact d28_43
    refine Closed.cons ?_ ?_
    · exact d28_44
    refine Closed.cons ?_ ?_
    · exact d28_43
    refine Closed.cons ?_ ?_
    · exact d28_44
    refine Closed.cons ?_ ?_
    · exact d28_43
    refine Closed.cons ?_ ?_
    · exact d28_44
    refine Closed.cons ?_ ?_
    · exact d28_44
    exact Closed.nil _
  have part1 : Closed 27 steps_27_16_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_44
    refine Closed.cons ?_ ?_
    · exact d28_44
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_17 : Dead 27 n27_17 := by
  refine Upper29.parent (es:=steps_27_17) (p:=page_27_17) ok_27_17 ?_
  have part0 : Closed 27 steps_27_17_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_45
    refine Closed.cons ?_ ?_
    · exact d28_46
    refine Closed.cons ?_ ?_
    · exact d28_46
    refine Closed.cons ?_ ?_
    · exact d28_46
    refine Closed.cons ?_ ?_
    · exact d28_46
    refine Closed.cons ?_ ?_
    · exact d28_47
    refine Closed.cons ?_ ?_
    · exact d28_47
    refine Closed.cons ?_ ?_
    · exact d28_48
    refine Closed.cons ?_ ?_
    · exact d28_49
    refine Closed.cons ?_ ?_
    · exact d28_48
    exact Closed.nil _
  have part1 : Closed 27 steps_27_17_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_49
    refine Closed.cons ?_ ?_
    · exact d28_50
    refine Closed.cons ?_ ?_
    · exact d28_49
    refine Closed.cons ?_ ?_
    · exact d28_49
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_18 : Dead 27 n27_18 := by
  refine Upper29.parent (es:=steps_27_18) (p:=page_27_18) ok_27_18 ?_
  have part0 : Closed 27 steps_27_18_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_51
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_52
    refine Closed.cons ?_ ?_
    · exact d28_53
    exact Closed.nil _
  have part1 : Closed 27 steps_27_18_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    exact Closed.nil _
  have part2 : Closed 27 steps_27_18_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_54
    exact Closed.nil _
  have part3 : Closed 27 steps_27_18_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_54
    refine Closed.cons ?_ ?_
    · exact d28_55
    exact Closed.nil _
  have part4 : Closed 27 steps_27_18_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_55
    refine Closed.cons ?_ ?_
    · exact d28_56
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_57
    exact Closed.nil _
  have part5 : Closed 27 steps_27_18_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_57
    refine Closed.cons ?_ ?_
    · exact d28_58
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    exact Closed.nil _
  have part6 : Closed 27 steps_27_18_6 := by
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    exact Closed.nil _
  have part7 : Closed 27 steps_27_18_7 := by
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_58
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    exact Closed.nil _
  have part8 : Closed 27 steps_27_18_8 := by
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_59
    refine Closed.cons ?_ ?_
    · exact d28_58
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_58
    exact Closed.nil _
  have part9 : Closed 27 steps_27_18_9 := by
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_60
    refine Closed.cons ?_ ?_
    · exact d28_61
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_62
    exact Closed.nil _
  have part10 : Closed 27 steps_27_18_10 := by
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_62
    refine Closed.cons ?_ ?_
    · exact d28_63
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5) part6) part7) part8) part9) part10)

theorem d27_19 : Dead 27 n27_19 := by
  refine Upper29.parent (es:=steps_27_19) (p:=page_27_19) ok_27_19 ?_
  refine Closed.cons ?_ ?_
  · exact d28_64
  refine Closed.cons ?_ ?_
  · exact d28_65
  refine Closed.cons ?_ ?_
  · exact d28_64
  refine Closed.cons ?_ ?_
  · exact d28_65
  refine Closed.cons ?_ ?_
  · exact d28_65
  refine Closed.cons ?_ ?_
  · exact d28_65
  exact Closed.nil _

theorem d27_20 : Dead 27 n27_20 := by
  refine Upper29.parent (es:=steps_27_20) (p:=page_27_20) ok_27_20 ?_
  exact Closed.nil _

theorem d27_21 : Dead 27 n27_21 := by
  refine Upper29.parent (es:=steps_27_21) (p:=page_27_21) ok_27_21 ?_
  have part0 : Closed 27 steps_27_21_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_66
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_68
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    exact Closed.nil _
  have part1 : Closed 27 steps_27_21_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_68
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_68
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_67
    refine Closed.cons ?_ ?_
    · exact d28_68
    refine Closed.cons ?_ ?_
    · exact d28_68
    refine Closed.cons ?_ ?_
    · exact d28_68
    refine Closed.cons ?_ ?_
    · exact d28_69
    exact Closed.nil _
  have part2 : Closed 27 steps_27_21_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_70
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_72
    refine Closed.cons ?_ ?_
    · exact d28_73
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_71
    exact Closed.nil _
  have part3 : Closed 27 steps_27_21_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_71
    refine Closed.cons ?_ ?_
    · exact d28_72
    refine Closed.cons ?_ ?_
    · exact d28_70
    refine Closed.cons ?_ ?_
    · exact d28_72
    refine Closed.cons ?_ ?_
    · exact d28_73
    refine Closed.cons ?_ ?_
    · exact d28_72
    refine Closed.cons ?_ ?_
    · exact d28_70
    refine Closed.cons ?_ ?_
    · exact d28_72
    refine Closed.cons ?_ ?_
    · exact d28_73
    refine Closed.cons ?_ ?_
    · exact d28_72
    exact Closed.nil _
  have part4 : Closed 27 steps_27_21_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_73
    refine Closed.cons ?_ ?_
    · exact d28_73
    refine Closed.cons ?_ ?_
    · exact d28_73
    refine Closed.cons ?_ ?_
    · exact d28_74
    refine Closed.cons ?_ ?_
    · exact d28_75
    refine Closed.cons ?_ ?_
    · exact d28_75
    refine Closed.cons ?_ ?_
    · exact d28_75
    refine Closed.cons ?_ ?_
    · exact d28_75
    refine Closed.cons ?_ ?_
    · exact d28_75
    refine Closed.cons ?_ ?_
    · exact d28_75
    exact Closed.nil _
  have part5 : Closed 27 steps_27_21_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_76
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5)

theorem d27_22 : Dead 27 n27_22 := by
  refine Upper29.parent (es:=steps_27_22) (p:=page_27_22) ok_27_22 ?_
  refine Closed.cons ?_ ?_
  · exact d28_77
  refine Closed.cons ?_ ?_
  · exact d28_78
  refine Closed.cons ?_ ?_
  · exact d28_79
  refine Closed.cons ?_ ?_
  · exact d28_80
  refine Closed.cons ?_ ?_
  · exact d28_80
  exact Closed.nil _

theorem d27_23 : Dead 27 n27_23 := by
  refine Upper29.parent (es:=steps_27_23) (p:=page_27_23) ok_27_23 ?_
  refine Closed.cons ?_ ?_
  · exact d28_81
  refine Closed.cons ?_ ?_
  · exact d28_82
  refine Closed.cons ?_ ?_
  · exact d28_82
  refine Closed.cons ?_ ?_
  · exact d28_83
  refine Closed.cons ?_ ?_
  · exact d28_83
  refine Closed.cons ?_ ?_
  · exact d28_84
  refine Closed.cons ?_ ?_
  · exact d28_85
  exact Closed.nil _

theorem d27_24 : Dead 27 n27_24 := by
  refine Upper29.parent (es:=steps_27_24) (p:=page_27_24) ok_27_24 ?_
  have part0 : Closed 27 steps_27_24_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_86
    refine Closed.cons ?_ ?_
    · exact d28_87
    refine Closed.cons ?_ ?_
    · exact d28_87
    refine Closed.cons ?_ ?_
    · exact d28_87
    refine Closed.cons ?_ ?_
    · exact d28_87
    refine Closed.cons ?_ ?_
    · exact d28_88
    refine Closed.cons ?_ ?_
    · exact d28_89
    refine Closed.cons ?_ ?_
    · exact d28_88
    refine Closed.cons ?_ ?_
    · exact d28_89
    refine Closed.cons ?_ ?_
    · exact d28_89
    exact Closed.nil _
  have part1 : Closed 27 steps_27_24_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_89
    refine Closed.cons ?_ ?_
    · exact d28_90
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_25 : Dead 27 n27_25 := by
  refine Upper29.parent (es:=steps_27_25) (p:=page_27_25) ok_27_25 ?_
  refine Closed.cons ?_ ?_
  · exact d28_91
  exact Closed.nil _

theorem d27_26 : Dead 27 n27_26 := by
  refine Upper29.parent (es:=steps_27_26) (p:=page_27_26) ok_27_26 ?_
  exact Closed.nil _

theorem d27_27 : Dead 27 n27_27 := by
  refine Upper29.parent (es:=steps_27_27) (p:=page_27_27) ok_27_27 ?_
  refine Closed.cons ?_ ?_
  · exact d28_92
  refine Closed.cons ?_ ?_
  · exact d28_93
  exact Closed.nil _

theorem d27_28 : Dead 27 n27_28 := by
  refine Upper29.parent (es:=steps_27_28) (p:=page_27_28) ok_27_28 ?_
  refine Closed.cons ?_ ?_
  · exact d28_94
  refine Closed.cons ?_ ?_
  · exact d28_95
  refine Closed.cons ?_ ?_
  · exact d28_95
  refine Closed.cons ?_ ?_
  · exact d28_96
  exact Closed.nil _

theorem d27_29 : Dead 27 n27_29 := by
  refine Upper29.parent (es:=steps_27_29) (p:=page_27_29) ok_27_29 ?_
  refine Closed.cons ?_ ?_
  · exact d28_97
  refine Closed.cons ?_ ?_
  · exact d28_98
  refine Closed.cons ?_ ?_
  · exact d28_98
  refine Closed.cons ?_ ?_
  · exact d28_99
  exact Closed.nil _

theorem d27_30 : Dead 27 n27_30 := by
  refine Upper29.parent (es:=steps_27_30) (p:=page_27_30) ok_27_30 ?_
  refine Closed.cons ?_ ?_
  · exact d28_100
  exact Closed.nil _

theorem d27_31 : Dead 27 n27_31 := by
  refine Upper29.parent (es:=steps_27_31) (p:=page_27_31) ok_27_31 ?_
  refine Closed.cons ?_ ?_
  · exact d28_101
  refine Closed.cons ?_ ?_
  · exact d28_102
  exact Closed.nil _

theorem d27_32 : Dead 27 n27_32 := by
  refine Upper29.parent (es:=steps_27_32) (p:=page_27_32) ok_27_32 ?_
  refine Closed.cons ?_ ?_
  · exact d28_103
  refine Closed.cons ?_ ?_
  · exact d28_104
  refine Closed.cons ?_ ?_
  · exact d28_104
  refine Closed.cons ?_ ?_
  · exact d28_105
  exact Closed.nil _

theorem d27_33 : Dead 27 n27_33 := by
  refine Upper29.parent (es:=steps_27_33) (p:=page_27_33) ok_27_33 ?_
  refine Closed.cons ?_ ?_
  · exact d28_106
  exact Closed.nil _

theorem d27_34 : Dead 27 n27_34 := by
  refine Upper29.parent (es:=steps_27_34) (p:=page_27_34) ok_27_34 ?_
  refine Closed.cons ?_ ?_
  · exact d28_107
  refine Closed.cons ?_ ?_
  · exact d28_108
  refine Closed.cons ?_ ?_
  · exact d28_109
  exact Closed.nil _

theorem d27_35 : Dead 27 n27_35 := by
  refine Upper29.parent (es:=steps_27_35) (p:=page_27_35) ok_27_35 ?_
  refine Closed.cons ?_ ?_
  · exact d28_110
  refine Closed.cons ?_ ?_
  · exact d28_111
  refine Closed.cons ?_ ?_
  · exact d28_112
  refine Closed.cons ?_ ?_
  · exact d28_112
  exact Closed.nil _

theorem d27_36 : Dead 27 n27_36 := by
  refine Upper29.parent (es:=steps_27_36) (p:=page_27_36) ok_27_36 ?_
  refine Closed.cons ?_ ?_
  · exact d28_113
  refine Closed.cons ?_ ?_
  · exact d28_114
  refine Closed.cons ?_ ?_
  · exact d28_114
  refine Closed.cons ?_ ?_
  · exact d28_115
  refine Closed.cons ?_ ?_
  · exact d28_115
  refine Closed.cons ?_ ?_
  · exact d28_116
  refine Closed.cons ?_ ?_
  · exact d28_117
  refine Closed.cons ?_ ?_
  · exact d28_118
  refine Closed.cons ?_ ?_
  · exact d28_117
  exact Closed.nil _

theorem d27_37 : Dead 27 n27_37 := by
  refine Upper29.parent (es:=steps_27_37) (p:=page_27_37) ok_27_37 ?_
  refine Closed.cons ?_ ?_
  · exact d28_119
  refine Closed.cons ?_ ?_
  · exact d28_120
  refine Closed.cons ?_ ?_
  · exact d28_120
  refine Closed.cons ?_ ?_
  · exact d28_121
  refine Closed.cons ?_ ?_
  · exact d28_122
  refine Closed.cons ?_ ?_
  · exact d28_122
  exact Closed.nil _

theorem d27_38 : Dead 27 n27_38 := by
  refine Upper29.parent (es:=steps_27_38) (p:=page_27_38) ok_27_38 ?_
  exact Closed.nil _

theorem d27_39 : Dead 27 n27_39 := by
  refine Upper29.parent (es:=steps_27_39) (p:=page_27_39) ok_27_39 ?_
  exact Closed.nil _

theorem d27_40 : Dead 27 n27_40 := by
  refine Upper29.parent (es:=steps_27_40) (p:=page_27_40) ok_27_40 ?_
  refine Closed.cons ?_ ?_
  · exact d28_123
  exact Closed.nil _

theorem d27_41 : Dead 27 n27_41 := by
  refine Upper29.parent (es:=steps_27_41) (p:=page_27_41) ok_27_41 ?_
  refine Closed.cons ?_ ?_
  · exact d28_124
  refine Closed.cons ?_ ?_
  · exact d28_125
  refine Closed.cons ?_ ?_
  · exact d28_125
  refine Closed.cons ?_ ?_
  · exact d28_126
  exact Closed.nil _

theorem d27_42 : Dead 27 n27_42 := by
  refine Upper29.parent (es:=steps_27_42) (p:=page_27_42) ok_27_42 ?_
  refine Closed.cons ?_ ?_
  · exact d28_127
  refine Closed.cons ?_ ?_
  · exact d28_128
  refine Closed.cons ?_ ?_
  · exact d28_128
  refine Closed.cons ?_ ?_
  · exact d28_128
  refine Closed.cons ?_ ?_
  · exact d28_128
  refine Closed.cons ?_ ?_
  · exact d28_128
  exact Closed.nil _

theorem d27_43 : Dead 27 n27_43 := by
  refine Upper29.parent (es:=steps_27_43) (p:=page_27_43) ok_27_43 ?_
  have part0 : Closed 27 steps_27_43_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_129
    refine Closed.cons ?_ ?_
    · exact d28_130
    refine Closed.cons ?_ ?_
    · exact d28_131
    refine Closed.cons ?_ ?_
    · exact d28_131
    refine Closed.cons ?_ ?_
    · exact d28_131
    refine Closed.cons ?_ ?_
    · exact d28_131
    refine Closed.cons ?_ ?_
    · exact d28_132
    refine Closed.cons ?_ ?_
    · exact d28_133
    refine Closed.cons ?_ ?_
    · exact d28_134
    refine Closed.cons ?_ ?_
    · exact d28_135
    exact Closed.nil _
  have part1 : Closed 27 steps_27_43_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_135
    refine Closed.cons ?_ ?_
    · exact d28_135
    refine Closed.cons ?_ ?_
    · exact d28_135
    refine Closed.cons ?_ ?_
    · exact d28_136
    refine Closed.cons ?_ ?_
    · exact d28_137
    refine Closed.cons ?_ ?_
    · exact d28_137
    refine Closed.cons ?_ ?_
    · exact d28_137
    refine Closed.cons ?_ ?_
    · exact d28_137
    refine Closed.cons ?_ ?_
    · exact d28_138
    refine Closed.cons ?_ ?_
    · exact d28_138
    exact Closed.nil _
  have part2 : Closed 27 steps_27_43_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_138
    refine Closed.cons ?_ ?_
    · exact d28_138
    refine Closed.cons ?_ ?_
    · exact d28_139
    refine Closed.cons ?_ ?_
    · exact d28_140
    refine Closed.cons ?_ ?_
    · exact d28_140
    refine Closed.cons ?_ ?_
    · exact d28_140
    refine Closed.cons ?_ ?_
    · exact d28_140
    refine Closed.cons ?_ ?_
    · exact d28_141
    refine Closed.cons ?_ ?_
    · exact d28_142
    refine Closed.cons ?_ ?_
    · exact d28_143
    exact Closed.nil _
  have part3 : Closed 27 steps_27_43_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_143
    refine Closed.cons ?_ ?_
    · exact d28_143
    refine Closed.cons ?_ ?_
    · exact d28_143
    refine Closed.cons ?_ ?_
    · exact d28_144
    refine Closed.cons ?_ ?_
    · exact d28_145
    refine Closed.cons ?_ ?_
    · exact d28_146
    refine Closed.cons ?_ ?_
    · exact d28_144
    refine Closed.cons ?_ ?_
    · exact d28_145
    refine Closed.cons ?_ ?_
    · exact d28_146
    refine Closed.cons ?_ ?_
    · exact d28_146
    exact Closed.nil _
  have part4 : Closed 27 steps_27_43_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_146
    refine Closed.cons ?_ ?_
    · exact d28_147
    refine Closed.cons ?_ ?_
    · exact d28_148
    refine Closed.cons ?_ ?_
    · exact d28_148
    refine Closed.cons ?_ ?_
    · exact d28_148
    refine Closed.cons ?_ ?_
    · exact d28_148
    refine Closed.cons ?_ ?_
    · exact d28_149
    refine Closed.cons ?_ ?_
    · exact d28_150
    refine Closed.cons ?_ ?_
    · exact d28_151
    refine Closed.cons ?_ ?_
    · exact d28_151
    exact Closed.nil _
  have part5 : Closed 27 steps_27_43_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_151
    refine Closed.cons ?_ ?_
    · exact d28_151
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5)

theorem d27_44 : Dead 27 n27_44 := by
  refine Upper29.parent (es:=steps_27_44) (p:=page_27_44) ok_27_44 ?_
  refine Closed.cons ?_ ?_
  · exact d28_152
  refine Closed.cons ?_ ?_
  · exact d28_152
  refine Closed.cons ?_ ?_
  · exact d28_153
  refine Closed.cons ?_ ?_
  · exact d28_154
  refine Closed.cons ?_ ?_
  · exact d28_155
  exact Closed.nil _

theorem d27_45 : Dead 27 n27_45 := by
  refine Upper29.parent (es:=steps_27_45) (p:=page_27_45) ok_27_45 ?_
  have part0 : Closed 27 steps_27_45_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_156
    refine Closed.cons ?_ ?_
    · exact d28_157
    refine Closed.cons ?_ ?_
    · exact d28_157
    refine Closed.cons ?_ ?_
    · exact d28_158
    refine Closed.cons ?_ ?_
    · exact d28_158
    refine Closed.cons ?_ ?_
    · exact d28_159
    refine Closed.cons ?_ ?_
    · exact d28_159
    refine Closed.cons ?_ ?_
    · exact d28_160
    refine Closed.cons ?_ ?_
    · exact d28_161
    refine Closed.cons ?_ ?_
    · exact d28_161
    exact Closed.nil _
  have part1 : Closed 27 steps_27_45_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_162
    refine Closed.cons ?_ ?_
    · exact d28_162
    refine Closed.cons ?_ ?_
    · exact d28_163
    refine Closed.cons ?_ ?_
    · exact d28_161
    refine Closed.cons ?_ ?_
    · exact d28_161
    refine Closed.cons ?_ ?_
    · exact d28_162
    refine Closed.cons ?_ ?_
    · exact d28_162
    refine Closed.cons ?_ ?_
    · exact d28_163
    refine Closed.cons ?_ ?_
    · exact d28_164
    refine Closed.cons ?_ ?_
    · exact d28_165
    exact Closed.nil _
  have part2 : Closed 27 steps_27_45_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_166
    refine Closed.cons ?_ ?_
    · exact d28_167
    refine Closed.cons ?_ ?_
    · exact d28_166
    refine Closed.cons ?_ ?_
    · exact d28_165
    refine Closed.cons ?_ ?_
    · exact d28_167
    refine Closed.cons ?_ ?_
    · exact d28_168
    refine Closed.cons ?_ ?_
    · exact d28_169
    refine Closed.cons ?_ ?_
    · exact d28_169
    refine Closed.cons ?_ ?_
    · exact d28_170
    refine Closed.cons ?_ ?_
    · exact d28_170
    exact Closed.nil _
  have part3 : Closed 27 steps_27_45_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_171
    refine Closed.cons ?_ ?_
    · exact d28_171
    refine Closed.cons ?_ ?_
    · exact d28_172
    refine Closed.cons ?_ ?_
    · exact d28_172
    refine Closed.cons ?_ ?_
    · exact d28_173
    refine Closed.cons ?_ ?_
    · exact d28_174
    refine Closed.cons ?_ ?_
    · exact d28_175
    refine Closed.cons ?_ ?_
    · exact d28_175
    refine Closed.cons ?_ ?_
    · exact d28_176
    refine Closed.cons ?_ ?_
    · exact d28_176
    exact Closed.nil _
  have part4 : Closed 27 steps_27_45_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_177
    refine Closed.cons ?_ ?_
    · exact d28_174
    refine Closed.cons ?_ ?_
    · exact d28_175
    refine Closed.cons ?_ ?_
    · exact d28_175
    refine Closed.cons ?_ ?_
    · exact d28_176
    refine Closed.cons ?_ ?_
    · exact d28_176
    refine Closed.cons ?_ ?_
    · exact d28_178
    refine Closed.cons ?_ ?_
    · exact d28_178
    refine Closed.cons ?_ ?_
    · exact d28_179
    refine Closed.cons ?_ ?_
    · exact d28_180
    exact Closed.nil _
  have part5 : Closed 27 steps_27_45_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_181
    refine Closed.cons ?_ ?_
    · exact d28_180
    refine Closed.cons ?_ ?_
    · exact d28_181
    refine Closed.cons ?_ ?_
    · exact d28_177
    refine Closed.cons ?_ ?_
    · exact d28_182
    refine Closed.cons ?_ ?_
    · exact d28_183
    refine Closed.cons ?_ ?_
    · exact d28_183
    refine Closed.cons ?_ ?_
    · exact d28_184
    refine Closed.cons ?_ ?_
    · exact d28_184
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5)

theorem d27_46 : Dead 27 n27_46 := by
  refine Upper29.parent (es:=steps_27_46) (p:=page_27_46) ok_27_46 ?_
  have part0 : Closed 27 steps_27_46_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_185
    refine Closed.cons ?_ ?_
    · exact d28_186
    refine Closed.cons ?_ ?_
    · exact d28_186
    refine Closed.cons ?_ ?_
    · exact d28_186
    refine Closed.cons ?_ ?_
    · exact d28_186
    refine Closed.cons ?_ ?_
    · exact d28_186
    refine Closed.cons ?_ ?_
    · exact d28_186
    refine Closed.cons ?_ ?_
    · exact d28_187
    refine Closed.cons ?_ ?_
    · exact d28_188
    refine Closed.cons ?_ ?_
    · exact d28_189
    exact Closed.nil _
  have part1 : Closed 27 steps_27_46_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_189
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_189
    refine Closed.cons ?_ ?_
    · exact d28_189
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_191
    refine Closed.cons ?_ ?_
    · exact d28_192
    refine Closed.cons ?_ ?_
    · exact d28_189
    exact Closed.nil _
  have part2 : Closed 27 steps_27_46_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_189
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_189
    refine Closed.cons ?_ ?_
    · exact d28_189
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_191
    refine Closed.cons ?_ ?_
    · exact d28_188
    refine Closed.cons ?_ ?_
    · exact d28_190
    exact Closed.nil _
  have part3 : Closed 27 steps_27_46_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_191
    refine Closed.cons ?_ ?_
    · exact d28_192
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_190
    refine Closed.cons ?_ ?_
    · exact d28_191
    refine Closed.cons ?_ ?_
    · exact d28_188
    refine Closed.cons ?_ ?_
    · exact d28_191
    refine Closed.cons ?_ ?_
    · exact d28_192
    refine Closed.cons ?_ ?_
    · exact d28_191
    exact Closed.nil _
  have part4 : Closed 27 steps_27_46_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_193
    refine Closed.cons ?_ ?_
    · exact d28_194
    refine Closed.cons ?_ ?_
    · exact d28_192
    refine Closed.cons ?_ ?_
    · exact d28_194
    refine Closed.cons ?_ ?_
    · exact d28_194
    refine Closed.cons ?_ ?_
    · exact d28_192
    refine Closed.cons ?_ ?_
    · exact d28_194
    refine Closed.cons ?_ ?_
    · exact d28_194
    refine Closed.cons ?_ ?_
    · exact d28_192
    refine Closed.cons ?_ ?_
    · exact d28_194
    exact Closed.nil _
  have part5 : Closed 27 steps_27_46_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_196
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_197
    exact Closed.nil _
  have part6 : Closed 27 steps_27_46_6 := by
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_199
    exact Closed.nil _
  have part7 : Closed 27 steps_27_46_7 := by
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_197
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    exact Closed.nil _
  have part8 : Closed 27 steps_27_46_8 := by
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_196
    refine Closed.cons ?_ ?_
    · exact d28_195
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_199
    refine Closed.cons ?_ ?_
    · exact d28_195
    exact Closed.nil _
  have part9 : Closed 27 steps_27_46_9 := by
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_196
    refine Closed.cons ?_ ?_
    · exact d28_199
    refine Closed.cons ?_ ?_
    · exact d28_199
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_199
    exact Closed.nil _
  have part10 : Closed 27 steps_27_46_10 := by
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    refine Closed.cons ?_ ?_
    · exact d28_198
    exact Closed.nil _
  have part11 : Closed 27 steps_27_46_11 := by
    refine Closed.cons ?_ ?_
    · exact d28_199
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_200
    refine Closed.cons ?_ ?_
    · exact d28_201
    refine Closed.cons ?_ ?_
    · exact d28_202
    refine Closed.cons ?_ ?_
    · exact d28_202
    refine Closed.cons ?_ ?_
    · exact d28_202
    refine Closed.cons ?_ ?_
    · exact d28_202
    exact Closed.nil _
  have part12 : Closed 27 steps_27_46_12 := by
    refine Closed.cons ?_ ?_
    · exact d28_202
    refine Closed.cons ?_ ?_
    · exact d28_202
    refine Closed.cons ?_ ?_
    · exact d28_203
    refine Closed.cons ?_ ?_
    · exact d28_204
    refine Closed.cons ?_ ?_
    · exact d28_204
    refine Closed.cons ?_ ?_
    · exact d28_204
    refine Closed.cons ?_ ?_
    · exact d28_204
    refine Closed.cons ?_ ?_
    · exact d28_204
    refine Closed.cons ?_ ?_
    · exact d28_204
    refine Closed.cons ?_ ?_
    · exact d28_205
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5) part6) part7) part8) part9) part10) part11) part12)

theorem d27_47 : Dead 27 n27_47 := by
  refine Upper29.parent (es:=steps_27_47) (p:=page_27_47) ok_27_47 ?_
  have part0 : Closed 27 steps_27_47_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_206
    refine Closed.cons ?_ ?_
    · exact d28_207
    refine Closed.cons ?_ ?_
    · exact d28_207
    refine Closed.cons ?_ ?_
    · exact d28_208
    refine Closed.cons ?_ ?_
    · exact d28_208
    refine Closed.cons ?_ ?_
    · exact d28_209
    refine Closed.cons ?_ ?_
    · exact d28_210
    refine Closed.cons ?_ ?_
    · exact d28_210
    refine Closed.cons ?_ ?_
    · exact d28_211
    refine Closed.cons ?_ ?_
    · exact d28_212
    exact Closed.nil _
  have part1 : Closed 27 steps_27_47_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_212
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_48 : Dead 27 n27_48 := by
  refine Upper29.parent (es:=steps_27_48) (p:=page_27_48) ok_27_48 ?_
  have part0 : Closed 27 steps_27_48_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_213
    refine Closed.cons ?_ ?_
    · exact d28_214
    refine Closed.cons ?_ ?_
    · exact d28_214
    refine Closed.cons ?_ ?_
    · exact d28_215
    refine Closed.cons ?_ ?_
    · exact d28_216
    refine Closed.cons ?_ ?_
    · exact d28_216
    refine Closed.cons ?_ ?_
    · exact d28_217
    refine Closed.cons ?_ ?_
    · exact d28_217
    refine Closed.cons ?_ ?_
    · exact d28_218
    refine Closed.cons ?_ ?_
    · exact d28_218
    exact Closed.nil _
  have part1 : Closed 27 steps_27_48_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_219
    refine Closed.cons ?_ ?_
    · exact d28_220
    refine Closed.cons ?_ ?_
    · exact d28_220
    refine Closed.cons ?_ ?_
    · exact d28_221
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_49 : Dead 27 n27_49 := by
  refine Upper29.parent (es:=steps_27_49) (p:=page_27_49) ok_27_49 ?_
  refine Closed.cons ?_ ?_
  · exact d28_222
  refine Closed.cons ?_ ?_
  · exact d28_222
  refine Closed.cons ?_ ?_
  · exact d28_223
  exact Closed.nil _

theorem d27_50 : Dead 27 n27_50 := by
  refine Upper29.parent (es:=steps_27_50) (p:=page_27_50) ok_27_50 ?_
  have part0 : Closed 27 steps_27_50_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_224
    refine Closed.cons ?_ ?_
    · exact d28_225
    refine Closed.cons ?_ ?_
    · exact d28_225
    refine Closed.cons ?_ ?_
    · exact d28_225
    refine Closed.cons ?_ ?_
    · exact d28_225
    refine Closed.cons ?_ ?_
    · exact d28_226
    refine Closed.cons ?_ ?_
    · exact d28_226
    refine Closed.cons ?_ ?_
    · exact d28_227
    refine Closed.cons ?_ ?_
    · exact d28_228
    refine Closed.cons ?_ ?_
    · exact d28_229
    exact Closed.nil _
  have part1 : Closed 27 steps_27_50_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_229
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_231
    refine Closed.cons ?_ ?_
    · exact d28_229
    refine Closed.cons ?_ ?_
    · exact d28_229
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_231
    refine Closed.cons ?_ ?_
    · exact d28_228
    exact Closed.nil _
  have part2 : Closed 27 steps_27_50_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_231
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_230
    refine Closed.cons ?_ ?_
    · exact d28_231
    refine Closed.cons ?_ ?_
    · exact d28_232
    refine Closed.cons ?_ ?_
    · exact d28_233
    refine Closed.cons ?_ ?_
    · exact d28_233
    refine Closed.cons ?_ ?_
    · exact d28_233
    exact Closed.nil _
  have part3 : Closed 27 steps_27_50_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_233
    refine Closed.cons ?_ ?_
    · exact d28_234
    refine Closed.cons ?_ ?_
    · exact d28_234
    refine Closed.cons ?_ ?_
    · exact d28_235
    refine Closed.cons ?_ ?_
    · exact d28_235
    refine Closed.cons ?_ ?_
    · exact d28_236
    refine Closed.cons ?_ ?_
    · exact d28_234
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_237
    exact Closed.nil _
  have part4 : Closed 27 steps_27_50_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_238
    refine Closed.cons ?_ ?_
    · exact d28_239
    refine Closed.cons ?_ ?_
    · exact d28_234
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_237
    refine Closed.cons ?_ ?_
    · exact d28_238
    refine Closed.cons ?_ ?_
    · exact d28_235
    exact Closed.nil _
  have part5 : Closed 27 steps_27_50_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_235
    refine Closed.cons ?_ ?_
    · exact d28_236
    refine Closed.cons ?_ ?_
    · exact d28_238
    refine Closed.cons ?_ ?_
    · exact d28_239
    refine Closed.cons ?_ ?_
    · exact d28_238
    refine Closed.cons ?_ ?_
    · exact d28_240
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_239
    refine Closed.cons ?_ ?_
    · exact d28_241
    exact Closed.nil _
  have part6 : Closed 27 steps_27_50_6 := by
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_239
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_241
    refine Closed.cons ?_ ?_
    · exact d28_242
    refine Closed.cons ?_ ?_
    · exact d28_243
    refine Closed.cons ?_ ?_
    · exact d28_243
    refine Closed.cons ?_ ?_
    · exact d28_243
    exact Closed.nil _
  have part7 : Closed 27 steps_27_50_7 := by
    refine Closed.cons ?_ ?_
    · exact d28_243
    refine Closed.cons ?_ ?_
    · exact d28_244
    refine Closed.cons ?_ ?_
    · exact d28_244
    refine Closed.cons ?_ ?_
    · exact d28_245
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5) part6) part7)

theorem d27_51 : Dead 27 n27_51 := by
  refine Upper29.parent (es:=steps_27_51) (p:=page_27_51) ok_27_51 ?_
  have part0 : Closed 27 steps_27_51_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_246
    refine Closed.cons ?_ ?_
    · exact d28_247
    refine Closed.cons ?_ ?_
    · exact d28_248
    refine Closed.cons ?_ ?_
    · exact d28_248
    refine Closed.cons ?_ ?_
    · exact d28_249
    refine Closed.cons ?_ ?_
    · exact d28_250
    refine Closed.cons ?_ ?_
    · exact d28_251
    refine Closed.cons ?_ ?_
    · exact d28_251
    refine Closed.cons ?_ ?_
    · exact d28_252
    refine Closed.cons ?_ ?_
    · exact d28_253
    exact Closed.nil _
  have part1 : Closed 27 steps_27_51_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_254
    refine Closed.cons ?_ ?_
    · exact d28_255
    refine Closed.cons ?_ ?_
    · exact d28_256
    refine Closed.cons ?_ ?_
    · exact d28_255
    refine Closed.cons ?_ ?_
    · exact d28_256
    refine Closed.cons ?_ ?_
    · exact d28_257
    refine Closed.cons ?_ ?_
    · exact d28_258
    refine Closed.cons ?_ ?_
    · exact d28_259
    refine Closed.cons ?_ ?_
    · exact d28_260
    refine Closed.cons ?_ ?_
    · exact d28_260
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_52 : Dead 27 n27_52 := by
  refine Upper29.parent (es:=steps_27_52) (p:=page_27_52) ok_27_52 ?_
  have part0 : Closed 27 steps_27_52_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_261
    refine Closed.cons ?_ ?_
    · exact d28_261
    refine Closed.cons ?_ ?_
    · exact d28_262
    refine Closed.cons ?_ ?_
    · exact d28_263
    refine Closed.cons ?_ ?_
    · exact d28_264
    refine Closed.cons ?_ ?_
    · exact d28_265
    refine Closed.cons ?_ ?_
    · exact d28_264
    refine Closed.cons ?_ ?_
    · exact d28_265
    refine Closed.cons ?_ ?_
    · exact d28_266
    refine Closed.cons ?_ ?_
    · exact d28_267
    exact Closed.nil _
  have part1 : Closed 27 steps_27_52_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_268
    refine Closed.cons ?_ ?_
    · exact d28_268
    refine Closed.cons ?_ ?_
    · exact d28_269
    refine Closed.cons ?_ ?_
    · exact d28_270
    refine Closed.cons ?_ ?_
    · exact d28_270
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_53 : Dead 27 n27_53 := by
  refine Upper29.parent (es:=steps_27_53) (p:=page_27_53) ok_27_53 ?_
  exact Closed.nil _

theorem d27_54 : Dead 27 n27_54 := by
  refine Upper29.parent (es:=steps_27_54) (p:=page_27_54) ok_27_54 ?_
  refine Closed.cons ?_ ?_
  · exact d28_271
  exact Closed.nil _

theorem d27_55 : Dead 27 n27_55 := by
  refine Upper29.parent (es:=steps_27_55) (p:=page_27_55) ok_27_55 ?_
  have part0 : Closed 27 steps_27_55_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_272
    refine Closed.cons ?_ ?_
    · exact d28_273
    refine Closed.cons ?_ ?_
    · exact d28_273
    refine Closed.cons ?_ ?_
    · exact d28_274
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_276
    refine Closed.cons ?_ ?_
    · exact d28_275
    exact Closed.nil _
  have part1 : Closed 27 steps_27_55_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_275
    refine Closed.cons ?_ ?_
    · exact d28_276
    refine Closed.cons ?_ ?_
    · exact d28_277
    refine Closed.cons ?_ ?_
    · exact d28_277
    refine Closed.cons ?_ ?_
    · exact d28_278
    refine Closed.cons ?_ ?_
    · exact d28_278
    refine Closed.cons ?_ ?_
    · exact d28_279
    refine Closed.cons ?_ ?_
    · exact d28_280
    exact Closed.nil _
  have part2 : Closed 27 steps_27_55_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_280
    refine Closed.cons ?_ ?_
    · exact d28_281
    refine Closed.cons ?_ ?_
    · exact d28_280
    refine Closed.cons ?_ ?_
    · exact d28_280
    refine Closed.cons ?_ ?_
    · exact d28_221
    refine Closed.cons ?_ ?_
    · exact d28_221
    refine Closed.cons ?_ ?_
    · exact d28_221
    refine Closed.cons ?_ ?_
    · exact d28_221
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_282
    exact Closed.nil _
  have part3 : Closed 27 steps_27_55_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_281
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_282
    refine Closed.cons ?_ ?_
    · exact d28_283
    refine Closed.cons ?_ ?_
    · exact d28_284
    refine Closed.cons ?_ ?_
    · exact d28_284
    exact Closed.nil _
  have part4 : Closed 27 steps_27_55_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_285
    refine Closed.cons ?_ ?_
    · exact d28_285
    refine Closed.cons ?_ ?_
    · exact d28_285
    refine Closed.cons ?_ ?_
    · exact d28_285
    refine Closed.cons ?_ ?_
    · exact d28_286
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4)

theorem d27_56 : Dead 27 n27_56 := by
  refine Upper29.parent (es:=steps_27_56) (p:=page_27_56) ok_27_56 ?_
  exact Closed.nil _

theorem d27_57 : Dead 27 n27_57 := by
  refine Upper29.parent (es:=steps_27_57) (p:=page_27_57) ok_27_57 ?_
  have part0 : Closed 27 steps_27_57_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_287
    refine Closed.cons ?_ ?_
    · exact d28_288
    refine Closed.cons ?_ ?_
    · exact d28_288
    refine Closed.cons ?_ ?_
    · exact d28_289
    refine Closed.cons ?_ ?_
    · exact d28_289
    refine Closed.cons ?_ ?_
    · exact d28_290
    refine Closed.cons ?_ ?_
    · exact d28_291
    refine Closed.cons ?_ ?_
    · exact d28_292
    refine Closed.cons ?_ ?_
    · exact d28_293
    refine Closed.cons ?_ ?_
    · exact d28_291
    exact Closed.nil _
  have part1 : Closed 27 steps_27_57_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_293
    refine Closed.cons ?_ ?_
    · exact d28_294
    refine Closed.cons ?_ ?_
    · exact d28_294
    refine Closed.cons ?_ ?_
    · exact d28_295
    refine Closed.cons ?_ ?_
    · exact d28_296
    refine Closed.cons ?_ ?_
    · exact d28_295
    refine Closed.cons ?_ ?_
    · exact d28_296
    refine Closed.cons ?_ ?_
    · exact d28_297
    refine Closed.cons ?_ ?_
    · exact d28_297
    refine Closed.cons ?_ ?_
    · exact d28_298
    exact Closed.nil _
  have part2 : Closed 27 steps_27_57_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_299
    refine Closed.cons ?_ ?_
    · exact d28_299
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d27_58 : Dead 27 n27_58 := by
  refine Upper29.parent (es:=steps_27_58) (p:=page_27_58) ok_27_58 ?_
  have part0 : Closed 27 steps_27_58_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_300
    refine Closed.cons ?_ ?_
    · exact d28_301
    refine Closed.cons ?_ ?_
    · exact d28_301
    refine Closed.cons ?_ ?_
    · exact d28_302
    refine Closed.cons ?_ ?_
    · exact d28_302
    refine Closed.cons ?_ ?_
    · exact d28_303
    refine Closed.cons ?_ ?_
    · exact d28_304
    refine Closed.cons ?_ ?_
    · exact d28_305
    refine Closed.cons ?_ ?_
    · exact d28_306
    refine Closed.cons ?_ ?_
    · exact d28_307
    exact Closed.nil _
  have part1 : Closed 27 steps_27_58_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_308
    refine Closed.cons ?_ ?_
    · exact d28_309
    refine Closed.cons ?_ ?_
    · exact d28_307
    refine Closed.cons ?_ ?_
    · exact d28_306
    refine Closed.cons ?_ ?_
    · exact d28_308
    refine Closed.cons ?_ ?_
    · exact d28_309
    refine Closed.cons ?_ ?_
    · exact d28_310
    refine Closed.cons ?_ ?_
    · exact d28_310
    refine Closed.cons ?_ ?_
    · exact d28_311
    refine Closed.cons ?_ ?_
    · exact d28_311
    exact Closed.nil _
  have part2 : Closed 27 steps_27_58_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_312
    refine Closed.cons ?_ ?_
    · exact d28_312
    refine Closed.cons ?_ ?_
    · exact d28_313
    refine Closed.cons ?_ ?_
    · exact d28_314
    refine Closed.cons ?_ ?_
    · exact d28_315
    refine Closed.cons ?_ ?_
    · exact d28_316
    refine Closed.cons ?_ ?_
    · exact d28_315
    refine Closed.cons ?_ ?_
    · exact d28_317
    refine Closed.cons ?_ ?_
    · exact d28_316
    refine Closed.cons ?_ ?_
    · exact d28_318
    exact Closed.nil _
  have part3 : Closed 27 steps_27_58_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_319
    refine Closed.cons ?_ ?_
    · exact d28_319
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append part0 part1) part2) part3)

theorem d27_59 : Dead 27 n27_59 := by
  refine Upper29.parent (es:=steps_27_59) (p:=page_27_59) ok_27_59 ?_
  refine Closed.cons ?_ ?_
  · exact d28_320
  refine Closed.cons ?_ ?_
  · exact d28_321
  refine Closed.cons ?_ ?_
  · exact d28_321
  refine Closed.cons ?_ ?_
  · exact d28_322
  refine Closed.cons ?_ ?_
  · exact d28_323
  refine Closed.cons ?_ ?_
  · exact d28_324
  refine Closed.cons ?_ ?_
  · exact d28_324
  refine Closed.cons ?_ ?_
  · exact d28_325
  exact Closed.nil _

theorem d27_60 : Dead 27 n27_60 := by
  refine Upper29.parent (es:=steps_27_60) (p:=page_27_60) ok_27_60 ?_
  exact Closed.nil _

theorem d27_61 : Dead 27 n27_61 := by
  refine Upper29.parent (es:=steps_27_61) (p:=page_27_61) ok_27_61 ?_
  refine Closed.cons ?_ ?_
  · exact d28_326
  exact Closed.nil _

theorem d27_62 : Dead 27 n27_62 := by
  refine Upper29.parent (es:=steps_27_62) (p:=page_27_62) ok_27_62 ?_
  refine Closed.cons ?_ ?_
  · exact d28_327
  refine Closed.cons ?_ ?_
  · exact d28_328
  refine Closed.cons ?_ ?_
  · exact d28_329
  exact Closed.nil _

theorem d27_63 : Dead 27 n27_63 := by
  refine Upper29.parent (es:=steps_27_63) (p:=page_27_63) ok_27_63 ?_
  refine Closed.cons ?_ ?_
  · exact d28_330
  refine Closed.cons ?_ ?_
  · exact d28_331
  refine Closed.cons ?_ ?_
  · exact d28_332
  refine Closed.cons ?_ ?_
  · exact d28_333
  refine Closed.cons ?_ ?_
  · exact d28_333
  refine Closed.cons ?_ ?_
  · exact d28_334
  refine Closed.cons ?_ ?_
  · exact d28_335
  exact Closed.nil _

theorem d27_64 : Dead 27 n27_64 := by
  refine Upper29.parent (es:=steps_27_64) (p:=page_27_64) ok_27_64 ?_
  have part0 : Closed 27 steps_27_64_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_336
    refine Closed.cons ?_ ?_
    · exact d28_337
    refine Closed.cons ?_ ?_
    · exact d28_338
    refine Closed.cons ?_ ?_
    · exact d28_339
    refine Closed.cons ?_ ?_
    · exact d28_340
    refine Closed.cons ?_ ?_
    · exact d28_341
    refine Closed.cons ?_ ?_
    · exact d28_342
    refine Closed.cons ?_ ?_
    · exact d28_343
    refine Closed.cons ?_ ?_
    · exact d28_344
    refine Closed.cons ?_ ?_
    · exact d28_345
    exact Closed.nil _
  have part1 : Closed 27 steps_27_64_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_346
    refine Closed.cons ?_ ?_
    · exact d28_347
    refine Closed.cons ?_ ?_
    · exact d28_348
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_65 : Dead 27 n27_65 := by
  refine Upper29.parent (es:=steps_27_65) (p:=page_27_65) ok_27_65 ?_
  have part0 : Closed 27 steps_27_65_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_349
    refine Closed.cons ?_ ?_
    · exact d28_350
    refine Closed.cons ?_ ?_
    · exact d28_351
    refine Closed.cons ?_ ?_
    · exact d28_352
    refine Closed.cons ?_ ?_
    · exact d28_351
    refine Closed.cons ?_ ?_
    · exact d28_352
    refine Closed.cons ?_ ?_
    · exact d28_353
    refine Closed.cons ?_ ?_
    · exact d28_354
    refine Closed.cons ?_ ?_
    · exact d28_355
    refine Closed.cons ?_ ?_
    · exact d28_355
    exact Closed.nil _
  have part1 : Closed 27 steps_27_65_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_356
    refine Closed.cons ?_ ?_
    · exact d28_357
    refine Closed.cons ?_ ?_
    · exact d28_357
    refine Closed.cons ?_ ?_
    · exact d28_358
    refine Closed.cons ?_ ?_
    · exact d28_359
    refine Closed.cons ?_ ?_
    · exact d28_360
    refine Closed.cons ?_ ?_
    · exact d28_361
    refine Closed.cons ?_ ?_
    · exact d28_362
    refine Closed.cons ?_ ?_
    · exact d28_363
    refine Closed.cons ?_ ?_
    · exact d28_362
    exact Closed.nil _
  have part2 : Closed 27 steps_27_65_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_363
    refine Closed.cons ?_ ?_
    · exact d28_364
    refine Closed.cons ?_ ?_
    · exact d28_365
    refine Closed.cons ?_ ?_
    · exact d28_366
    refine Closed.cons ?_ ?_
    · exact d28_366
    refine Closed.cons ?_ ?_
    · exact d28_367
    refine Closed.cons ?_ ?_
    · exact d28_368
    refine Closed.cons ?_ ?_
    · exact d28_369
    refine Closed.cons ?_ ?_
    · exact d28_370
    refine Closed.cons ?_ ?_
    · exact d28_371
    exact Closed.nil _
  have part3 : Closed 27 steps_27_65_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_371
    refine Closed.cons ?_ ?_
    · exact d28_372
    refine Closed.cons ?_ ?_
    · exact d28_373
    refine Closed.cons ?_ ?_
    · exact d28_374
    refine Closed.cons ?_ ?_
    · exact d28_375
    refine Closed.cons ?_ ?_
    · exact d28_374
    refine Closed.cons ?_ ?_
    · exact d28_375
    refine Closed.cons ?_ ?_
    · exact d28_376
    refine Closed.cons ?_ ?_
    · exact d28_377
    refine Closed.cons ?_ ?_
    · exact d28_378
    exact Closed.nil _
  have part4 : Closed 27 steps_27_65_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_377
    refine Closed.cons ?_ ?_
    · exact d28_378
    refine Closed.cons ?_ ?_
    · exact d28_379
    refine Closed.cons ?_ ?_
    · exact d28_379
    refine Closed.cons ?_ ?_
    · exact d28_380
    refine Closed.cons ?_ ?_
    · exact d28_381
    refine Closed.cons ?_ ?_
    · exact d28_382
    refine Closed.cons ?_ ?_
    · exact d28_383
    refine Closed.cons ?_ ?_
    · exact d28_383
    refine Closed.cons ?_ ?_
    · exact d28_384
    exact Closed.nil _
  have part5 : Closed 27 steps_27_65_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_384
    refine Closed.cons ?_ ?_
    · exact d28_385
    refine Closed.cons ?_ ?_
    · exact d28_386
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5)

theorem d27_66 : Dead 27 n27_66 := by
  refine Upper29.parent (es:=steps_27_66) (p:=page_27_66) ok_27_66 ?_
  have part0 : Closed 27 steps_27_66_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_387
    refine Closed.cons ?_ ?_
    · exact d28_387
    refine Closed.cons ?_ ?_
    · exact d28_388
    refine Closed.cons ?_ ?_
    · exact d28_389
    refine Closed.cons ?_ ?_
    · exact d28_390
    refine Closed.cons ?_ ?_
    · exact d28_391
    refine Closed.cons ?_ ?_
    · exact d28_390
    refine Closed.cons ?_ ?_
    · exact d28_391
    refine Closed.cons ?_ ?_
    · exact d28_392
    refine Closed.cons ?_ ?_
    · exact d28_392
    exact Closed.nil _
  have part1 : Closed 27 steps_27_66_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_393
    refine Closed.cons ?_ ?_
    · exact d28_394
    refine Closed.cons ?_ ?_
    · exact d28_395
    refine Closed.cons ?_ ?_
    · exact d28_396
    refine Closed.cons ?_ ?_
    · exact d28_397
    refine Closed.cons ?_ ?_
    · exact d28_398
    refine Closed.cons ?_ ?_
    · exact d28_396
    refine Closed.cons ?_ ?_
    · exact d28_395
    refine Closed.cons ?_ ?_
    · exact d28_397
    refine Closed.cons ?_ ?_
    · exact d28_398
    exact Closed.nil _
  have part2 : Closed 27 steps_27_66_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_399
    refine Closed.cons ?_ ?_
    · exact d28_400
    refine Closed.cons ?_ ?_
    · exact d28_400
    refine Closed.cons ?_ ?_
    · exact d28_401
    refine Closed.cons ?_ ?_
    · exact d28_402
    refine Closed.cons ?_ ?_
    · exact d28_401
    refine Closed.cons ?_ ?_
    · exact d28_402
    refine Closed.cons ?_ ?_
    · exact d28_403
    refine Closed.cons ?_ ?_
    · exact d28_403
    refine Closed.cons ?_ ?_
    · exact d28_404
    exact Closed.nil _
  have part3 : Closed 27 steps_27_66_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_405
    refine Closed.cons ?_ ?_
    · exact d28_405
    refine Closed.cons ?_ ?_
    · exact d28_406
    refine Closed.cons ?_ ?_
    · exact d28_407
    refine Closed.cons ?_ ?_
    · exact d28_408
    refine Closed.cons ?_ ?_
    · exact d28_409
    refine Closed.cons ?_ ?_
    · exact d28_406
    refine Closed.cons ?_ ?_
    · exact d28_407
    refine Closed.cons ?_ ?_
    · exact d28_408
    refine Closed.cons ?_ ?_
    · exact d28_409
    exact Closed.nil _
  have part4 : Closed 27 steps_27_66_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_410
    refine Closed.cons ?_ ?_
    · exact d28_411
    refine Closed.cons ?_ ?_
    · exact d28_412
    refine Closed.cons ?_ ?_
    · exact d28_412
    refine Closed.cons ?_ ?_
    · exact d28_413
    refine Closed.cons ?_ ?_
    · exact d28_413
    refine Closed.cons ?_ ?_
    · exact d28_414
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4)

theorem d27_67 : Dead 27 n27_67 := by
  refine Upper29.parent (es:=steps_27_67) (p:=page_27_67) ok_27_67 ?_
  have part0 : Closed 27 steps_27_67_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_415
    refine Closed.cons ?_ ?_
    · exact d28_416
    refine Closed.cons ?_ ?_
    · exact d28_416
    refine Closed.cons ?_ ?_
    · exact d28_416
    refine Closed.cons ?_ ?_
    · exact d28_416
    refine Closed.cons ?_ ?_
    · exact d28_417
    refine Closed.cons ?_ ?_
    · exact d28_418
    refine Closed.cons ?_ ?_
    · exact d28_419
    refine Closed.cons ?_ ?_
    · exact d28_419
    refine Closed.cons ?_ ?_
    · exact d28_420
    exact Closed.nil _
  have part1 : Closed 27 steps_27_67_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_419
    refine Closed.cons ?_ ?_
    · exact d28_419
    refine Closed.cons ?_ ?_
    · exact d28_420
    refine Closed.cons ?_ ?_
    · exact d28_418
    refine Closed.cons ?_ ?_
    · exact d28_420
    refine Closed.cons ?_ ?_
    · exact d28_420
    refine Closed.cons ?_ ?_
    · exact d28_421
    refine Closed.cons ?_ ?_
    · exact d28_422
    refine Closed.cons ?_ ?_
    · exact d28_422
    refine Closed.cons ?_ ?_
    · exact d28_422
    exact Closed.nil _
  have part2 : Closed 27 steps_27_67_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_422
    refine Closed.cons ?_ ?_
    · exact d28_423
    refine Closed.cons ?_ ?_
    · exact d28_423
    refine Closed.cons ?_ ?_
    · exact d28_424
    refine Closed.cons ?_ ?_
    · exact d28_423
    refine Closed.cons ?_ ?_
    · exact d28_425
    refine Closed.cons ?_ ?_
    · exact d28_425
    refine Closed.cons ?_ ?_
    · exact d28_426
    refine Closed.cons ?_ ?_
    · exact d28_427
    refine Closed.cons ?_ ?_
    · exact d28_427
    exact Closed.nil _
  have part3 : Closed 27 steps_27_67_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_428
    refine Closed.cons ?_ ?_
    · exact d28_423
    refine Closed.cons ?_ ?_
    · exact d28_425
    refine Closed.cons ?_ ?_
    · exact d28_425
    refine Closed.cons ?_ ?_
    · exact d28_426
    refine Closed.cons ?_ ?_
    · exact d28_427
    refine Closed.cons ?_ ?_
    · exact d28_427
    refine Closed.cons ?_ ?_
    · exact d28_424
    refine Closed.cons ?_ ?_
    · exact d28_426
    refine Closed.cons ?_ ?_
    · exact d28_428
    exact Closed.nil _
  have part4 : Closed 27 steps_27_67_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_426
    refine Closed.cons ?_ ?_
    · exact d28_429
    refine Closed.cons ?_ ?_
    · exact d28_430
    refine Closed.cons ?_ ?_
    · exact d28_428
    refine Closed.cons ?_ ?_
    · exact d28_430
    refine Closed.cons ?_ ?_
    · exact d28_427
    refine Closed.cons ?_ ?_
    · exact d28_427
    refine Closed.cons ?_ ?_
    · exact d28_430
    refine Closed.cons ?_ ?_
    · exact d28_428
    refine Closed.cons ?_ ?_
    · exact d28_427
    exact Closed.nil _
  have part5 : Closed 27 steps_27_67_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_427
    refine Closed.cons ?_ ?_
    · exact d28_430
    refine Closed.cons ?_ ?_
    · exact d28_431
    refine Closed.cons ?_ ?_
    · exact d28_431
    refine Closed.cons ?_ ?_
    · exact d28_432
    refine Closed.cons ?_ ?_
    · exact d28_431
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_433
    exact Closed.nil _
  have part6 : Closed 27 steps_27_67_6 := by
    refine Closed.cons ?_ ?_
    · exact d28_434
    refine Closed.cons ?_ ?_
    · exact d28_431
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_432
    refine Closed.cons ?_ ?_
    · exact d28_434
    refine Closed.cons ?_ ?_
    · exact d28_434
    refine Closed.cons ?_ ?_
    · exact d28_435
    refine Closed.cons ?_ ?_
    · exact d28_436
    refine Closed.cons ?_ ?_
    · exact d28_436
    exact Closed.nil _
  have part7 : Closed 27 steps_27_67_7 := by
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_433
    refine Closed.cons ?_ ?_
    · exact d28_434
    refine Closed.cons ?_ ?_
    · exact d28_436
    refine Closed.cons ?_ ?_
    · exact d28_436
    refine Closed.cons ?_ ?_
    · exact d28_435
    refine Closed.cons ?_ ?_
    · exact d28_437
    refine Closed.cons ?_ ?_
    · exact d28_438
    refine Closed.cons ?_ ?_
    · exact d28_438
    refine Closed.cons ?_ ?_
    · exact d28_438
    exact Closed.nil _
  have part8 : Closed 27 steps_27_67_8 := by
    refine Closed.cons ?_ ?_
    · exact d28_438
    refine Closed.cons ?_ ?_
    · exact d28_439
    refine Closed.cons ?_ ?_
    · exact d28_440
    refine Closed.cons ?_ ?_
    · exact d28_440
    refine Closed.cons ?_ ?_
    · exact d28_441
    refine Closed.cons ?_ ?_
    · exact d28_440
    refine Closed.cons ?_ ?_
    · exact d28_440
    refine Closed.cons ?_ ?_
    · exact d28_441
    refine Closed.cons ?_ ?_
    · exact d28_441
    refine Closed.cons ?_ ?_
    · exact d28_441
    exact Closed.nil _
  have part9 : Closed 27 steps_27_67_9 := by
    refine Closed.cons ?_ ?_
    · exact d28_442
    refine Closed.cons ?_ ?_
    · exact d28_443
    refine Closed.cons ?_ ?_
    · exact d28_443
    refine Closed.cons ?_ ?_
    · exact d28_443
    refine Closed.cons ?_ ?_
    · exact d28_443
    refine Closed.cons ?_ ?_
    · exact d28_444
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5) part6) part7) part8) part9)

theorem d27_68 : Dead 27 n27_68 := by
  refine Upper29.parent (es:=steps_27_68) (p:=page_27_68) ok_27_68 ?_
  exact Closed.nil _

theorem d27_69 : Dead 27 n27_69 := by
  refine Upper29.parent (es:=steps_27_69) (p:=page_27_69) ok_27_69 ?_
  refine Closed.cons ?_ ?_
  · exact d28_445
  refine Closed.cons ?_ ?_
  · exact d28_446
  refine Closed.cons ?_ ?_
  · exact d28_446
  refine Closed.cons ?_ ?_
  · exact d28_446
  refine Closed.cons ?_ ?_
  · exact d28_447
  refine Closed.cons ?_ ?_
  · exact d28_448
  exact Closed.nil _

theorem d27_70 : Dead 27 n27_70 := by
  refine Upper29.parent (es:=steps_27_70) (p:=page_27_70) ok_27_70 ?_
  refine Closed.cons ?_ ?_
  · exact d28_449
  refine Closed.cons ?_ ?_
  · exact d28_450
  refine Closed.cons ?_ ?_
  · exact d28_451
  refine Closed.cons ?_ ?_
  · exact d28_452
  refine Closed.cons ?_ ?_
  · exact d28_453
  refine Closed.cons ?_ ?_
  · exact d28_454
  exact Closed.nil _

theorem d27_71 : Dead 27 n27_71 := by
  refine Upper29.parent (es:=steps_27_71) (p:=page_27_71) ok_27_71 ?_
  have part0 : Closed 27 steps_27_71_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_455
    refine Closed.cons ?_ ?_
    · exact d28_456
    refine Closed.cons ?_ ?_
    · exact d28_456
    refine Closed.cons ?_ ?_
    · exact d28_457
    refine Closed.cons ?_ ?_
    · exact d28_458
    refine Closed.cons ?_ ?_
    · exact d28_459
    refine Closed.cons ?_ ?_
    · exact d28_460
    refine Closed.cons ?_ ?_
    · exact d28_461
    refine Closed.cons ?_ ?_
    · exact d28_460
    refine Closed.cons ?_ ?_
    · exact d28_461
    exact Closed.nil _
  have part1 : Closed 27 steps_27_71_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_462
    refine Closed.cons ?_ ?_
    · exact d28_463
    refine Closed.cons ?_ ?_
    · exact d28_463
    refine Closed.cons ?_ ?_
    · exact d28_464
    refine Closed.cons ?_ ?_
    · exact d28_465
    refine Closed.cons ?_ ?_
    · exact d28_465
    refine Closed.cons ?_ ?_
    · exact d28_466
    refine Closed.cons ?_ ?_
    · exact d28_467
    refine Closed.cons ?_ ?_
    · exact d28_468
    refine Closed.cons ?_ ?_
    · exact d28_468
    exact Closed.nil _
  have part2 : Closed 27 steps_27_71_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_469
    refine Closed.cons ?_ ?_
    · exact d28_470
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d27_72 : Dead 27 n27_72 := by
  refine Upper29.parent (es:=steps_27_72) (p:=page_27_72) ok_27_72 ?_
  refine Closed.cons ?_ ?_
  · exact d28_471
  refine Closed.cons ?_ ?_
  · exact d28_472
  refine Closed.cons ?_ ?_
  · exact d28_473
  refine Closed.cons ?_ ?_
  · exact d28_474
  refine Closed.cons ?_ ?_
  · exact d28_475
  refine Closed.cons ?_ ?_
  · exact d28_476
  refine Closed.cons ?_ ?_
  · exact d28_477
  refine Closed.cons ?_ ?_
  · exact d28_478
  refine Closed.cons ?_ ?_
  · exact d28_479
  refine Closed.cons ?_ ?_
  · exact d28_480
  exact Closed.nil _

theorem d27_73 : Dead 27 n27_73 := by
  refine Upper29.parent (es:=steps_27_73) (p:=page_27_73) ok_27_73 ?_
  have part0 : Closed 27 steps_27_73_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_481
    refine Closed.cons ?_ ?_
    · exact d28_482
    refine Closed.cons ?_ ?_
    · exact d28_482
    refine Closed.cons ?_ ?_
    · exact d28_483
    refine Closed.cons ?_ ?_
    · exact d28_484
    refine Closed.cons ?_ ?_
    · exact d28_484
    refine Closed.cons ?_ ?_
    · exact d28_485
    refine Closed.cons ?_ ?_
    · exact d28_486
    refine Closed.cons ?_ ?_
    · exact d28_486
    refine Closed.cons ?_ ?_
    · exact d28_487
    exact Closed.nil _
  have part1 : Closed 27 steps_27_73_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_488
    refine Closed.cons ?_ ?_
    · exact d28_489
    refine Closed.cons ?_ ?_
    · exact d28_490
    refine Closed.cons ?_ ?_
    · exact d28_490
    refine Closed.cons ?_ ?_
    · exact d28_491
    refine Closed.cons ?_ ?_
    · exact d28_492
    refine Closed.cons ?_ ?_
    · exact d28_492
    refine Closed.cons ?_ ?_
    · exact d28_493
    refine Closed.cons ?_ ?_
    · exact d28_489
    refine Closed.cons ?_ ?_
    · exact d28_490
    exact Closed.nil _
  have part2 : Closed 27 steps_27_73_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_490
    refine Closed.cons ?_ ?_
    · exact d28_491
    refine Closed.cons ?_ ?_
    · exact d28_492
    refine Closed.cons ?_ ?_
    · exact d28_492
    refine Closed.cons ?_ ?_
    · exact d28_494
    refine Closed.cons ?_ ?_
    · exact d28_495
    refine Closed.cons ?_ ?_
    · exact d28_493
    refine Closed.cons ?_ ?_
    · exact d28_495
    refine Closed.cons ?_ ?_
    · exact d28_496
    refine Closed.cons ?_ ?_
    · exact d28_496
    exact Closed.nil _
  have part3 : Closed 27 steps_27_73_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_497
    refine Closed.cons ?_ ?_
    · exact d28_498
    refine Closed.cons ?_ ?_
    · exact d28_499
    refine Closed.cons ?_ ?_
    · exact d28_499
    refine Closed.cons ?_ ?_
    · exact d28_500
    refine Closed.cons ?_ ?_
    · exact d28_498
    refine Closed.cons ?_ ?_
    · exact d28_501
    refine Closed.cons ?_ ?_
    · exact d28_502
    refine Closed.cons ?_ ?_
    · exact d28_503
    refine Closed.cons ?_ ?_
    · exact d28_503
    exact Closed.nil _
  have part4 : Closed 27 steps_27_73_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_504
    refine Closed.cons ?_ ?_
    · exact d28_504
    refine Closed.cons ?_ ?_
    · exact d28_499
    refine Closed.cons ?_ ?_
    · exact d28_499
    refine Closed.cons ?_ ?_
    · exact d28_500
    refine Closed.cons ?_ ?_
    · exact d28_502
    refine Closed.cons ?_ ?_
    · exact d28_503
    refine Closed.cons ?_ ?_
    · exact d28_503
    refine Closed.cons ?_ ?_
    · exact d28_504
    refine Closed.cons ?_ ?_
    · exact d28_504
    exact Closed.nil _
  have part5 : Closed 27 steps_27_73_5 := by
    refine Closed.cons ?_ ?_
    · exact d28_505
    refine Closed.cons ?_ ?_
    · exact d28_505
    refine Closed.cons ?_ ?_
    · exact d28_506
    refine Closed.cons ?_ ?_
    · exact d28_507
    refine Closed.cons ?_ ?_
    · exact d28_507
    refine Closed.cons ?_ ?_
    · exact d28_508
    refine Closed.cons ?_ ?_
    · exact d28_509
    refine Closed.cons ?_ ?_
    · exact d28_509
    refine Closed.cons ?_ ?_
    · exact d28_510
    refine Closed.cons ?_ ?_
    · exact d28_511
    exact Closed.nil _
  have part6 : Closed 27 steps_27_73_6 := by
    refine Closed.cons ?_ ?_
    · exact d28_511
    refine Closed.cons ?_ ?_
    · exact d28_512
    refine Closed.cons ?_ ?_
    · exact d28_512
    refine Closed.cons ?_ ?_
    · exact d28_513
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4) part5) part6)

theorem d27_74 : Dead 27 n27_74 := by
  refine Upper29.parent (es:=steps_27_74) (p:=page_27_74) ok_27_74 ?_
  refine Closed.cons ?_ ?_
  · exact d28_514
  refine Closed.cons ?_ ?_
  · exact d28_515
  refine Closed.cons ?_ ?_
  · exact d28_516
  refine Closed.cons ?_ ?_
  · exact d28_517
  refine Closed.cons ?_ ?_
  · exact d28_518
  refine Closed.cons ?_ ?_
  · exact d28_519
  refine Closed.cons ?_ ?_
  · exact d28_520
  refine Closed.cons ?_ ?_
  · exact d28_521
  refine Closed.cons ?_ ?_
  · exact d28_522
  exact Closed.nil _

theorem d27_75 : Dead 27 n27_75 := by
  refine Upper29.parent (es:=steps_27_75) (p:=page_27_75) ok_27_75 ?_
  have part0 : Closed 27 steps_27_75_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_523
    refine Closed.cons ?_ ?_
    · exact d28_524
    refine Closed.cons ?_ ?_
    · exact d28_525
    refine Closed.cons ?_ ?_
    · exact d28_526
    refine Closed.cons ?_ ?_
    · exact d28_527
    refine Closed.cons ?_ ?_
    · exact d28_528
    refine Closed.cons ?_ ?_
    · exact d28_529
    refine Closed.cons ?_ ?_
    · exact d28_530
    refine Closed.cons ?_ ?_
    · exact d28_531
    refine Closed.cons ?_ ?_
    · exact d28_532
    exact Closed.nil _
  have part1 : Closed 27 steps_27_75_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_533
    refine Closed.cons ?_ ?_
    · exact d28_534
    refine Closed.cons ?_ ?_
    · exact d28_535
    refine Closed.cons ?_ ?_
    · exact d28_536
    refine Closed.cons ?_ ?_
    · exact d28_537
    refine Closed.cons ?_ ?_
    · exact d28_538
    refine Closed.cons ?_ ?_
    · exact d28_539
    refine Closed.cons ?_ ?_
    · exact d28_540
    refine Closed.cons ?_ ?_
    · exact d28_541
    refine Closed.cons ?_ ?_
    · exact d28_542
    exact Closed.nil _
  have part2 : Closed 27 steps_27_75_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_543
    refine Closed.cons ?_ ?_
    · exact d28_544
    refine Closed.cons ?_ ?_
    · exact d28_545
    refine Closed.cons ?_ ?_
    · exact d28_546
    refine Closed.cons ?_ ?_
    · exact d28_547
    refine Closed.cons ?_ ?_
    · exact d28_548
    refine Closed.cons ?_ ?_
    · exact d28_549
    refine Closed.cons ?_ ?_
    · exact d28_550
    refine Closed.cons ?_ ?_
    · exact d28_551
    refine Closed.cons ?_ ?_
    · exact d28_552
    exact Closed.nil _
  have part3 : Closed 27 steps_27_75_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_553
    refine Closed.cons ?_ ?_
    · exact d28_554
    refine Closed.cons ?_ ?_
    · exact d28_555
    refine Closed.cons ?_ ?_
    · exact d28_556
    refine Closed.cons ?_ ?_
    · exact d28_557
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append part0 part1) part2) part3)

theorem d27_76 : Dead 27 n27_76 := by
  refine Upper29.parent (es:=steps_27_76) (p:=page_27_76) ok_27_76 ?_
  have part0 : Closed 27 steps_27_76_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_558
    refine Closed.cons ?_ ?_
    · exact d28_559
    refine Closed.cons ?_ ?_
    · exact d28_559
    refine Closed.cons ?_ ?_
    · exact d28_560
    refine Closed.cons ?_ ?_
    · exact d28_561
    refine Closed.cons ?_ ?_
    · exact d28_561
    refine Closed.cons ?_ ?_
    · exact d28_562
    refine Closed.cons ?_ ?_
    · exact d28_563
    refine Closed.cons ?_ ?_
    · exact d28_564
    refine Closed.cons ?_ ?_
    · exact d28_565
    exact Closed.nil _
  have part1 : Closed 27 steps_27_76_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_564
    refine Closed.cons ?_ ?_
    · exact d28_566
    refine Closed.cons ?_ ?_
    · exact d28_567
    refine Closed.cons ?_ ?_
    · exact d28_565
    refine Closed.cons ?_ ?_
    · exact d28_567
    refine Closed.cons ?_ ?_
    · exact d28_568
    refine Closed.cons ?_ ?_
    · exact d28_569
    refine Closed.cons ?_ ?_
    · exact d28_570
    refine Closed.cons ?_ ?_
    · exact d28_569
    refine Closed.cons ?_ ?_
    · exact d28_571
    exact Closed.nil _
  have part2 : Closed 27 steps_27_76_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_572
    refine Closed.cons ?_ ?_
    · exact d28_570
    refine Closed.cons ?_ ?_
    · exact d28_572
    refine Closed.cons ?_ ?_
    · exact d28_573
    refine Closed.cons ?_ ?_
    · exact d28_574
    refine Closed.cons ?_ ?_
    · exact d28_574
    refine Closed.cons ?_ ?_
    · exact d28_575
    refine Closed.cons ?_ ?_
    · exact d28_576
    refine Closed.cons ?_ ?_
    · exact d28_577
    refine Closed.cons ?_ ?_
    · exact d28_577
    exact Closed.nil _
  have part3 : Closed 27 steps_27_76_3 := by
    refine Closed.cons ?_ ?_
    · exact d28_578
    refine Closed.cons ?_ ?_
    · exact d28_579
    refine Closed.cons ?_ ?_
    · exact d28_579
    refine Closed.cons ?_ ?_
    · exact d28_580
    refine Closed.cons ?_ ?_
    · exact d28_581
    refine Closed.cons ?_ ?_
    · exact d28_582
    refine Closed.cons ?_ ?_
    · exact d28_581
    refine Closed.cons ?_ ?_
    · exact d28_583
    refine Closed.cons ?_ ?_
    · exact d28_584
    refine Closed.cons ?_ ?_
    · exact d28_582
    exact Closed.nil _
  have part4 : Closed 27 steps_27_76_4 := by
    refine Closed.cons ?_ ?_
    · exact d28_584
    refine Closed.cons ?_ ?_
    · exact d28_585
    refine Closed.cons ?_ ?_
    · exact d28_586
    refine Closed.cons ?_ ?_
    · exact d28_586
    refine Closed.cons ?_ ?_
    · exact d28_587
    exact Closed.nil _
  exact (Closed.append (Closed.append (Closed.append (Closed.append part0 part1) part2) part3) part4)

theorem d27_77 : Dead 27 n27_77 := by
  refine Upper29.parent (es:=steps_27_77) (p:=page_27_77) ok_27_77 ?_
  have part0 : Closed 27 steps_27_77_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_588
    refine Closed.cons ?_ ?_
    · exact d28_589
    refine Closed.cons ?_ ?_
    · exact d28_590
    refine Closed.cons ?_ ?_
    · exact d28_591
    refine Closed.cons ?_ ?_
    · exact d28_592
    refine Closed.cons ?_ ?_
    · exact d28_593
    refine Closed.cons ?_ ?_
    · exact d28_594
    refine Closed.cons ?_ ?_
    · exact d28_595
    refine Closed.cons ?_ ?_
    · exact d28_596
    refine Closed.cons ?_ ?_
    · exact d28_597
    exact Closed.nil _
  have part1 : Closed 27 steps_27_77_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_598
    refine Closed.cons ?_ ?_
    · exact d28_599
    refine Closed.cons ?_ ?_
    · exact d28_600
    refine Closed.cons ?_ ?_
    · exact d28_601
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_78 : Dead 27 n27_78 := by
  refine Upper29.parent (es:=steps_27_78) (p:=page_27_78) ok_27_78 ?_
  have part0 : Closed 27 steps_27_78_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_602
    refine Closed.cons ?_ ?_
    · exact d28_603
    refine Closed.cons ?_ ?_
    · exact d28_604
    refine Closed.cons ?_ ?_
    · exact d28_605
    refine Closed.cons ?_ ?_
    · exact d28_606
    refine Closed.cons ?_ ?_
    · exact d28_607
    refine Closed.cons ?_ ?_
    · exact d28_608
    refine Closed.cons ?_ ?_
    · exact d28_609
    refine Closed.cons ?_ ?_
    · exact d28_610
    refine Closed.cons ?_ ?_
    · exact d28_611
    exact Closed.nil _
  have part1 : Closed 27 steps_27_78_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_612
    refine Closed.cons ?_ ?_
    · exact d28_613
    refine Closed.cons ?_ ?_
    · exact d28_608
    refine Closed.cons ?_ ?_
    · exact d28_614
    refine Closed.cons ?_ ?_
    · exact d28_615
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d27_79 : Dead 27 n27_79 := by
  refine Upper29.parent (es:=steps_27_79) (p:=page_27_79) ok_27_79 ?_
  have part0 : Closed 27 steps_27_79_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_616
    refine Closed.cons ?_ ?_
    · exact d28_617
    refine Closed.cons ?_ ?_
    · exact d28_617
    refine Closed.cons ?_ ?_
    · exact d28_618
    refine Closed.cons ?_ ?_
    · exact d28_619
    refine Closed.cons ?_ ?_
    · exact d28_620
    refine Closed.cons ?_ ?_
    · exact d28_620
    refine Closed.cons ?_ ?_
    · exact d28_621
    refine Closed.cons ?_ ?_
    · exact d28_622
    refine Closed.cons ?_ ?_
    · exact d28_622
    exact Closed.nil _
  have part1 : Closed 27 steps_27_79_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_623
    refine Closed.cons ?_ ?_
    · exact d28_624
    refine Closed.cons ?_ ?_
    · exact d28_625
    refine Closed.cons ?_ ?_
    · exact d28_626
    refine Closed.cons ?_ ?_
    · exact d28_627
    refine Closed.cons ?_ ?_
    · exact d28_627
    refine Closed.cons ?_ ?_
    · exact d28_628
    refine Closed.cons ?_ ?_
    · exact d28_629
    refine Closed.cons ?_ ?_
    · exact d28_630
    refine Closed.cons ?_ ?_
    · exact d28_630
    exact Closed.nil _
  have part2 : Closed 27 steps_27_79_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_631
    refine Closed.cons ?_ ?_
    · exact d28_632
    refine Closed.cons ?_ ?_
    · exact d28_632
    refine Closed.cons ?_ ?_
    · exact d28_633
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d27_80 : Dead 27 n27_80 := by
  refine Upper29.parent (es:=steps_27_80) (p:=page_27_80) ok_27_80 ?_
  refine Closed.cons ?_ ?_
  · exact d28_634
  refine Closed.cons ?_ ?_
  · exact d28_635
  exact Closed.nil _

theorem d27_81 : Dead 27 n27_81 := by
  refine Upper29.parent (es:=steps_27_81) (p:=page_27_81) ok_27_81 ?_
  refine Closed.cons ?_ ?_
  · exact d28_636
  refine Closed.cons ?_ ?_
  · exact d28_637
  refine Closed.cons ?_ ?_
  · exact d28_638
  exact Closed.nil _

theorem d27_82 : Dead 27 n27_82 := by
  refine Upper29.parent (es:=steps_27_82) (p:=page_27_82) ok_27_82 ?_
  have part0 : Closed 27 steps_27_82_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_639
    refine Closed.cons ?_ ?_
    · exact d28_640
    refine Closed.cons ?_ ?_
    · exact d28_641
    refine Closed.cons ?_ ?_
    · exact d28_642
    refine Closed.cons ?_ ?_
    · exact d28_642
    refine Closed.cons ?_ ?_
    · exact d28_643
    refine Closed.cons ?_ ?_
    · exact d28_644
    refine Closed.cons ?_ ?_
    · exact d28_645
    refine Closed.cons ?_ ?_
    · exact d28_646
    refine Closed.cons ?_ ?_
    · exact d28_646
    exact Closed.nil _
  have part1 : Closed 27 steps_27_82_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_647
    refine Closed.cons ?_ ?_
    · exact d28_648
    refine Closed.cons ?_ ?_
    · exact d28_648
    refine Closed.cons ?_ ?_
    · exact d28_649
    refine Closed.cons ?_ ?_
    · exact d28_650
    refine Closed.cons ?_ ?_
    · exact d28_651
    refine Closed.cons ?_ ?_
    · exact d28_651
    refine Closed.cons ?_ ?_
    · exact d28_652
    refine Closed.cons ?_ ?_
    · exact d28_653
    refine Closed.cons ?_ ?_
    · exact d28_654
    exact Closed.nil _
  have part2 : Closed 27 steps_27_82_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_654
    refine Closed.cons ?_ ?_
    · exact d28_655
    refine Closed.cons ?_ ?_
    · exact d28_656
    refine Closed.cons ?_ ?_
    · exact d28_657
    refine Closed.cons ?_ ?_
    · exact d28_658
    refine Closed.cons ?_ ?_
    · exact d28_658
    refine Closed.cons ?_ ?_
    · exact d28_659
    refine Closed.cons ?_ ?_
    · exact d28_660
    refine Closed.cons ?_ ?_
    · exact d28_661
    refine Closed.cons ?_ ?_
    · exact d28_661
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d27_83 : Dead 27 n27_83 := by
  refine Upper29.parent (es:=steps_27_83) (p:=page_27_83) ok_27_83 ?_
  refine Closed.cons ?_ ?_
  · exact d28_662
  refine Closed.cons ?_ ?_
  · exact d28_663
  refine Closed.cons ?_ ?_
  · exact d28_664
  refine Closed.cons ?_ ?_
  · exact d28_665
  refine Closed.cons ?_ ?_
  · exact d28_666
  exact Closed.nil _

theorem d27_84 : Dead 27 n27_84 := by
  refine Upper29.parent (es:=steps_27_84) (p:=page_27_84) ok_27_84 ?_
  refine Closed.cons ?_ ?_
  · exact d28_667
  refine Closed.cons ?_ ?_
  · exact d28_668
  refine Closed.cons ?_ ?_
  · exact d28_669
  refine Closed.cons ?_ ?_
  · exact d28_670
  refine Closed.cons ?_ ?_
  · exact d28_671
  refine Closed.cons ?_ ?_
  · exact d28_672
  refine Closed.cons ?_ ?_
  · exact d28_672
  exact Closed.nil _

theorem d27_85 : Dead 27 n27_85 := by
  refine Upper29.parent (es:=steps_27_85) (p:=page_27_85) ok_27_85 ?_
  exact Closed.nil _

theorem d27_86 : Dead 27 n27_86 := by
  refine Upper29.parent (es:=steps_27_86) (p:=page_27_86) ok_27_86 ?_
  have part0 : Closed 27 steps_27_86_0 := by
    refine Closed.cons ?_ ?_
    · exact d28_673
    refine Closed.cons ?_ ?_
    · exact d28_674
    refine Closed.cons ?_ ?_
    · exact d28_674
    refine Closed.cons ?_ ?_
    · exact d28_674
    refine Closed.cons ?_ ?_
    · exact d28_674
    refine Closed.cons ?_ ?_
    · exact d28_675
    refine Closed.cons ?_ ?_
    · exact d28_676
    refine Closed.cons ?_ ?_
    · exact d28_677
    refine Closed.cons ?_ ?_
    · exact d28_677
    refine Closed.cons ?_ ?_
    · exact d28_677
    exact Closed.nil _
  have part1 : Closed 27 steps_27_86_1 := by
    refine Closed.cons ?_ ?_
    · exact d28_677
    refine Closed.cons ?_ ?_
    · exact d28_676
    refine Closed.cons ?_ ?_
    · exact d28_678
    refine Closed.cons ?_ ?_
    · exact d28_679
    refine Closed.cons ?_ ?_
    · exact d28_679
    refine Closed.cons ?_ ?_
    · exact d28_680
    refine Closed.cons ?_ ?_
    · exact d28_681
    refine Closed.cons ?_ ?_
    · exact d28_681
    refine Closed.cons ?_ ?_
    · exact d28_681
    refine Closed.cons ?_ ?_
    · exact d28_681
    exact Closed.nil _
  have part2 : Closed 27 steps_27_86_2 := by
    refine Closed.cons ?_ ?_
    · exact d28_682
    refine Closed.cons ?_ ?_
    · exact d28_683
    refine Closed.cons ?_ ?_
    · exact d28_683
    refine Closed.cons ?_ ?_
    · exact d28_683
    refine Closed.cons ?_ ?_
    · exact d28_683
    refine Closed.cons ?_ ?_
    · exact d28_684
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d27_87 : Dead 27 n27_87 := by
  refine Upper29.parent (es:=steps_27_87) (p:=page_27_87) ok_27_87 ?_
  refine Closed.cons ?_ ?_
  · exact d28_685
  exact Closed.nil _

theorem d27_88 : Dead 27 n27_88 := by
  refine Upper29.parent (es:=steps_27_88) (p:=page_27_88) ok_27_88 ?_
  refine Closed.cons ?_ ?_
  · exact d28_686
  refine Closed.cons ?_ ?_
  · exact d28_687
  refine Closed.cons ?_ ?_
  · exact d28_687
  refine Closed.cons ?_ ?_
  · exact d28_688
  exact Closed.nil _

theorem d27_89 : Dead 27 n27_89 := by
  refine Upper29.parent (es:=steps_27_89) (p:=page_27_89) ok_27_89 ?_
  refine Closed.cons ?_ ?_
  · exact d28_689
  exact Closed.nil _

theorem d27_90 : Dead 27 n27_90 := by
  refine Upper29.parent (es:=steps_27_90) (p:=page_27_90) ok_27_90 ?_
  refine Closed.cons ?_ ?_
  · exact d28_690
  refine Closed.cons ?_ ?_
  · exact d28_691
  refine Closed.cons ?_ ?_
  · exact d28_692
  exact Closed.nil _

theorem d27_91 : Dead 27 n27_91 := by
  refine Upper29.parent (es:=steps_27_91) (p:=page_27_91) ok_27_91 ?_
  refine Closed.cons ?_ ?_
  · exact d28_693
  refine Closed.cons ?_ ?_
  · exact d28_694
  exact Closed.nil _

theorem d27_92 : Dead 27 n27_92 := by
  refine Upper29.parent (es:=steps_27_92) (p:=page_27_92) ok_27_92 ?_
  refine Closed.cons ?_ ?_
  · exact d28_695
  exact Closed.nil _

theorem d26_0 : Dead 26 n26_0 := by
  refine Upper29.parent (es:=steps_26_0) (p:=page_26_0) ok_26_0 ?_
  refine Closed.cons ?_ ?_
  · exact d27_0
  exact Closed.nil _

theorem d26_1 : Dead 26 n26_1 := by
  refine Upper29.parent (es:=steps_26_1) (p:=page_26_1) ok_26_1 ?_
  refine Closed.cons ?_ ?_
  · exact d27_1
  exact Closed.nil _

theorem d26_2 : Dead 26 n26_2 := by
  refine Upper29.parent (es:=steps_26_2) (p:=page_26_2) ok_26_2 ?_
  refine Closed.cons ?_ ?_
  · exact d27_2
  refine Closed.cons ?_ ?_
  · exact d27_3
  exact Closed.nil _

theorem d26_3 : Dead 26 n26_3 := by
  refine Upper29.parent (es:=steps_26_3) (p:=page_26_3) ok_26_3 ?_
  have part0 : Closed 26 steps_26_3_0 := by
    refine Closed.cons ?_ ?_
    · exact d27_4
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_5
    refine Closed.cons ?_ ?_
    · exact d27_6
    exact Closed.nil _
  have part1 : Closed 26 steps_26_3_1 := by
    refine Closed.cons ?_ ?_
    · exact d27_7
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d26_4 : Dead 26 n26_4 := by
  refine Upper29.parent (es:=steps_26_4) (p:=page_26_4) ok_26_4 ?_
  refine Closed.cons ?_ ?_
  · exact d27_8
  exact Closed.nil _

theorem d26_5 : Dead 26 n26_5 := by
  refine Upper29.parent (es:=steps_26_5) (p:=page_26_5) ok_26_5 ?_
  exact Closed.nil _

theorem d26_6 : Dead 26 n26_6 := by
  refine Upper29.parent (es:=steps_26_6) (p:=page_26_6) ok_26_6 ?_
  refine Closed.cons ?_ ?_
  · exact d27_9
  refine Closed.cons ?_ ?_
  · exact d27_10
  refine Closed.cons ?_ ?_
  · exact d27_11
  exact Closed.nil _

theorem d26_7 : Dead 26 n26_7 := by
  refine Upper29.parent (es:=steps_26_7) (p:=page_26_7) ok_26_7 ?_
  refine Closed.cons ?_ ?_
  · exact d27_12
  refine Closed.cons ?_ ?_
  · exact d27_13
  refine Closed.cons ?_ ?_
  · exact d27_13
  refine Closed.cons ?_ ?_
  · exact d27_14
  refine Closed.cons ?_ ?_
  · exact d27_14
  refine Closed.cons ?_ ?_
  · exact d27_15
  exact Closed.nil _

theorem d26_8 : Dead 26 n26_8 := by
  refine Upper29.parent (es:=steps_26_8) (p:=page_26_8) ok_26_8 ?_
  have part0 : Closed 26 steps_26_8_0 := by
    refine Closed.cons ?_ ?_
    · exact d27_16
    refine Closed.cons ?_ ?_
    · exact d27_17
    refine Closed.cons ?_ ?_
    · exact d27_17
    refine Closed.cons ?_ ?_
    · exact d27_17
    refine Closed.cons ?_ ?_
    · exact d27_17
    refine Closed.cons ?_ ?_
    · exact d27_17
    refine Closed.cons ?_ ?_
    · exact d27_17
    refine Closed.cons ?_ ?_
    · exact d27_18
    refine Closed.cons ?_ ?_
    · exact d27_19
    refine Closed.cons ?_ ?_
    · exact d27_20
    exact Closed.nil _
  have part1 : Closed 26 steps_26_8_1 := by
    refine Closed.cons ?_ ?_
    · exact d27_19
    refine Closed.cons ?_ ?_
    · exact d27_20
    refine Closed.cons ?_ ?_
    · exact d27_19
    refine Closed.cons ?_ ?_
    · exact d27_20
    refine Closed.cons ?_ ?_
    · exact d27_20
    refine Closed.cons ?_ ?_
    · exact d27_20
    refine Closed.cons ?_ ?_
    · exact d27_20
    refine Closed.cons ?_ ?_
    · exact d27_21
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d26_9 : Dead 26 n26_9 := by
  refine Upper29.parent (es:=steps_26_9) (p:=page_26_9) ok_26_9 ?_
  refine Closed.cons ?_ ?_
  · exact d27_22
  refine Closed.cons ?_ ?_
  · exact d27_23
  refine Closed.cons ?_ ?_
  · exact d27_23
  refine Closed.cons ?_ ?_
  · exact d27_23
  refine Closed.cons ?_ ?_
  · exact d27_23
  refine Closed.cons ?_ ?_
  · exact d27_24
  exact Closed.nil _

theorem d26_10 : Dead 26 n26_10 := by
  refine Upper29.parent (es:=steps_26_10) (p:=page_26_10) ok_26_10 ?_
  refine Closed.cons ?_ ?_
  · exact d27_25
  refine Closed.cons ?_ ?_
  · exact d27_25
  refine Closed.cons ?_ ?_
  · exact d27_26
  exact Closed.nil _

theorem d26_11 : Dead 26 n26_11 := by
  refine Upper29.parent (es:=steps_26_11) (p:=page_26_11) ok_26_11 ?_
  refine Closed.cons ?_ ?_
  · exact d27_27
  refine Closed.cons ?_ ?_
  · exact d27_28
  refine Closed.cons ?_ ?_
  · exact d27_28
  refine Closed.cons ?_ ?_
  · exact d27_29
  exact Closed.nil _

theorem d26_12 : Dead 26 n26_12 := by
  refine Upper29.parent (es:=steps_26_12) (p:=page_26_12) ok_26_12 ?_
  refine Closed.cons ?_ ?_
  · exact d27_30
  exact Closed.nil _

theorem d26_13 : Dead 26 n26_13 := by
  refine Upper29.parent (es:=steps_26_13) (p:=page_26_13) ok_26_13 ?_
  refine Closed.cons ?_ ?_
  · exact d27_31
  refine Closed.cons ?_ ?_
  · exact d27_32
  refine Closed.cons ?_ ?_
  · exact d27_32
  refine Closed.cons ?_ ?_
  · exact d27_33
  exact Closed.nil _

theorem d26_14 : Dead 26 n26_14 := by
  refine Upper29.parent (es:=steps_26_14) (p:=page_26_14) ok_26_14 ?_
  refine Closed.cons ?_ ?_
  · exact d27_34
  exact Closed.nil _

theorem d26_15 : Dead 26 n26_15 := by
  refine Upper29.parent (es:=steps_26_15) (p:=page_26_15) ok_26_15 ?_
  refine Closed.cons ?_ ?_
  · exact d27_35
  refine Closed.cons ?_ ?_
  · exact d27_36
  refine Closed.cons ?_ ?_
  · exact d27_37
  refine Closed.cons ?_ ?_
  · exact d27_38
  refine Closed.cons ?_ ?_
  · exact d27_39
  refine Closed.cons ?_ ?_
  · exact d27_39
  exact Closed.nil _

theorem d26_16 : Dead 26 n26_16 := by
  refine Upper29.parent (es:=steps_26_16) (p:=page_26_16) ok_26_16 ?_
  refine Closed.cons ?_ ?_
  · exact d27_40
  refine Closed.cons ?_ ?_
  · exact d27_41
  refine Closed.cons ?_ ?_
  · exact d27_41
  refine Closed.cons ?_ ?_
  · exact d27_42
  exact Closed.nil _

theorem d26_17 : Dead 26 n26_17 := by
  refine Upper29.parent (es:=steps_26_17) (p:=page_26_17) ok_26_17 ?_
  have part0 : Closed 26 steps_26_17_0 := by
    refine Closed.cons ?_ ?_
    · exact d27_43
    refine Closed.cons ?_ ?_
    · exact d27_44
    refine Closed.cons ?_ ?_
    · exact d27_44
    refine Closed.cons ?_ ?_
    · exact d27_45
    refine Closed.cons ?_ ?_
    · exact d27_44
    refine Closed.cons ?_ ?_
    · exact d27_44
    refine Closed.cons ?_ ?_
    · exact d27_45
    refine Closed.cons ?_ ?_
    · exact d27_45
    refine Closed.cons ?_ ?_
    · exact d27_45
    refine Closed.cons ?_ ?_
    · exact d27_46
    exact Closed.nil _
  have part1 : Closed 26 steps_26_17_1 := by
    refine Closed.cons ?_ ?_
    · exact d27_47
    refine Closed.cons ?_ ?_
    · exact d27_48
    refine Closed.cons ?_ ?_
    · exact d27_47
    refine Closed.cons ?_ ?_
    · exact d27_48
    refine Closed.cons ?_ ?_
    · exact d27_48
    refine Closed.cons ?_ ?_
    · exact d27_48
    refine Closed.cons ?_ ?_
    · exact d27_49
    refine Closed.cons ?_ ?_
    · exact d27_49
    refine Closed.cons ?_ ?_
    · exact d27_49
    refine Closed.cons ?_ ?_
    · exact d27_49
    exact Closed.nil _
  have part2 : Closed 26 steps_26_17_2 := by
    refine Closed.cons ?_ ?_
    · exact d27_50
    exact Closed.nil _
  exact (Closed.append (Closed.append part0 part1) part2)

theorem d26_18 : Dead 26 n26_18 := by
  refine Upper29.parent (es:=steps_26_18) (p:=page_26_18) ok_26_18 ?_
  exact Closed.nil _

theorem d26_19 : Dead 26 n26_19 := by
  refine Upper29.parent (es:=steps_26_19) (p:=page_26_19) ok_26_19 ?_
  refine Closed.cons ?_ ?_
  · exact d27_51
  refine Closed.cons ?_ ?_
  · exact d27_52
  refine Closed.cons ?_ ?_
  · exact d27_52
  refine Closed.cons ?_ ?_
  · exact d27_53
  refine Closed.cons ?_ ?_
  · exact d27_54
  refine Closed.cons ?_ ?_
  · exact d27_54
  refine Closed.cons ?_ ?_
  · exact d27_55
  exact Closed.nil _

theorem d26_20 : Dead 26 n26_20 := by
  refine Upper29.parent (es:=steps_26_20) (p:=page_26_20) ok_26_20 ?_
  refine Closed.cons ?_ ?_
  · exact d27_56
  refine Closed.cons ?_ ?_
  · exact d27_57
  refine Closed.cons ?_ ?_
  · exact d27_58
  refine Closed.cons ?_ ?_
  · exact d27_59
  refine Closed.cons ?_ ?_
  · exact d27_60
  refine Closed.cons ?_ ?_
  · exact d27_61
  refine Closed.cons ?_ ?_
  · exact d27_62
  exact Closed.nil _

theorem d26_21 : Dead 26 n26_21 := by
  refine Upper29.parent (es:=steps_26_21) (p:=page_26_21) ok_26_21 ?_
  have part0 : Closed 26 steps_26_21_0 := by
    refine Closed.cons ?_ ?_
    · exact d27_63
    refine Closed.cons ?_ ?_
    · exact d27_64
    refine Closed.cons ?_ ?_
    · exact d27_64
    refine Closed.cons ?_ ?_
    · exact d27_65
    refine Closed.cons ?_ ?_
    · exact d27_66
    refine Closed.cons ?_ ?_
    · exact d27_66
    refine Closed.cons ?_ ?_
    · exact d27_67
    refine Closed.cons ?_ ?_
    · exact d27_68
    refine Closed.cons ?_ ?_
    · exact d27_68
    refine Closed.cons ?_ ?_
    · exact d27_69
    exact Closed.nil _
  have part1 : Closed 26 steps_26_21_1 := by
    refine Closed.cons ?_ ?_
    · exact d27_70
    refine Closed.cons ?_ ?_
    · exact d27_70
    refine Closed.cons ?_ ?_
    · exact d27_71
    refine Closed.cons ?_ ?_
    · exact d27_72
    refine Closed.cons ?_ ?_
    · exact d27_72
    refine Closed.cons ?_ ?_
    · exact d27_73
    exact Closed.nil _
  exact (Closed.append part0 part1)

theorem d26_22 : Dead 26 n26_22 := by
  refine Upper29.parent (es:=steps_26_22) (p:=page_26_22) ok_26_22 ?_
  refine Closed.cons ?_ ?_
  · exact d27_74
  refine Closed.cons ?_ ?_
  · exact d27_75
  refine Closed.cons ?_ ?_
  · exact d27_76
  refine Closed.cons ?_ ?_
  · exact d27_77
  refine Closed.cons ?_ ?_
  · exact d27_78
  refine Closed.cons ?_ ?_
  · exact d27_79
  refine Closed.cons ?_ ?_
  · exact d27_80
  exact Closed.nil _

theorem d26_23 : Dead 26 n26_23 := by
  refine Upper29.parent (es:=steps_26_23) (p:=page_26_23) ok_26_23 ?_
  refine Closed.cons ?_ ?_
  · exact d27_81
  refine Closed.cons ?_ ?_
  · exact d27_82
  refine Closed.cons ?_ ?_
  · exact d27_83
  refine Closed.cons ?_ ?_
  · exact d27_84
  refine Closed.cons ?_ ?_
  · exact d27_85
  refine Closed.cons ?_ ?_
  · exact d27_85
  refine Closed.cons ?_ ?_
  · exact d27_86
  exact Closed.nil _

theorem d26_24 : Dead 26 n26_24 := by
  refine Upper29.parent (es:=steps_26_24) (p:=page_26_24) ok_26_24 ?_
  refine Closed.cons ?_ ?_
  · exact d27_87
  refine Closed.cons ?_ ?_
  · exact d27_88
  refine Closed.cons ?_ ?_
  · exact d27_89
  exact Closed.nil _

theorem d26_25 : Dead 26 n26_25 := by
  refine Upper29.parent (es:=steps_26_25) (p:=page_26_25) ok_26_25 ?_
  refine Closed.cons ?_ ?_
  · exact d27_90
  refine Closed.cons ?_ ?_
  · exact d27_91
  exact Closed.nil _

theorem d26_26 : Dead 26 n26_26 := by
  refine Upper29.parent (es:=steps_26_26) (p:=page_26_26) ok_26_26 ?_
  refine Closed.cons ?_ ?_
  · exact d27_92
  exact Closed.nil _

theorem d25_0 : Dead 25 n25_0 := by
  refine Upper29.parent (es:=steps_25_0) (p:=page_25_0) ok_25_0 ?_
  refine Closed.cons ?_ ?_
  · exact d26_0
  exact Closed.nil _

theorem d25_1 : Dead 25 n25_1 := by
  refine Upper29.parent (es:=steps_25_1) (p:=page_25_1) ok_25_1 ?_
  refine Closed.cons ?_ ?_
  · exact d26_1
  exact Closed.nil _

theorem d25_2 : Dead 25 n25_2 := by
  refine Upper29.parent (es:=steps_25_2) (p:=page_25_2) ok_25_2 ?_
  refine Closed.cons ?_ ?_
  · exact d26_2
  exact Closed.nil _

theorem d25_3 : Dead 25 n25_3 := by
  refine Upper29.parent (es:=steps_25_3) (p:=page_25_3) ok_25_3 ?_
  refine Closed.cons ?_ ?_
  · exact d26_3
  refine Closed.cons ?_ ?_
  · exact d26_4
  exact Closed.nil _

theorem d25_4 : Dead 25 n25_4 := by
  refine Upper29.parent (es:=steps_25_4) (p:=page_25_4) ok_25_4 ?_
  refine Closed.cons ?_ ?_
  · exact d26_5
  exact Closed.nil _

theorem d25_5 : Dead 25 n25_5 := by
  refine Upper29.parent (es:=steps_25_5) (p:=page_25_5) ok_25_5 ?_
  refine Closed.cons ?_ ?_
  · exact d26_6
  refine Closed.cons ?_ ?_
  · exact d26_7
  refine Closed.cons ?_ ?_
  · exact d26_7
  refine Closed.cons ?_ ?_
  · exact d26_7
  refine Closed.cons ?_ ?_
  · exact d26_7
  refine Closed.cons ?_ ?_
  · exact d26_8
  refine Closed.cons ?_ ?_
  · exact d26_9
  exact Closed.nil _

theorem d25_6 : Dead 25 n25_6 := by
  refine Upper29.parent (es:=steps_25_6) (p:=page_25_6) ok_25_6 ?_
  refine Closed.cons ?_ ?_
  · exact d26_10
  refine Closed.cons ?_ ?_
  · exact d26_10
  refine Closed.cons ?_ ?_
  · exact d26_11
  exact Closed.nil _

theorem d25_7 : Dead 25 n25_7 := by
  refine Upper29.parent (es:=steps_25_7) (p:=page_25_7) ok_25_7 ?_
  refine Closed.cons ?_ ?_
  · exact d26_12
  refine Closed.cons ?_ ?_
  · exact d26_13
  refine Closed.cons ?_ ?_
  · exact d26_14
  exact Closed.nil _

theorem d25_8 : Dead 25 n25_8 := by
  refine Upper29.parent (es:=steps_25_8) (p:=page_25_8) ok_25_8 ?_
  refine Closed.cons ?_ ?_
  · exact d26_15
  refine Closed.cons ?_ ?_
  · exact d26_16
  refine Closed.cons ?_ ?_
  · exact d26_16
  refine Closed.cons ?_ ?_
  · exact d26_17
  refine Closed.cons ?_ ?_
  · exact d26_18
  refine Closed.cons ?_ ?_
  · exact d26_19
  exact Closed.nil _

theorem d25_9 : Dead 25 n25_9 := by
  refine Upper29.parent (es:=steps_25_9) (p:=page_25_9) ok_25_9 ?_
  refine Closed.cons ?_ ?_
  · exact d26_20
  refine Closed.cons ?_ ?_
  · exact d26_21
  refine Closed.cons ?_ ?_
  · exact d26_22
  refine Closed.cons ?_ ?_
  · exact d26_23
  exact Closed.nil _

theorem d25_10 : Dead 25 n25_10 := by
  refine Upper29.parent (es:=steps_25_10) (p:=page_25_10) ok_25_10 ?_
  refine Closed.cons ?_ ?_
  · exact d26_24
  refine Closed.cons ?_ ?_
  · exact d26_25
  exact Closed.nil _

theorem d25_11 : Dead 25 n25_11 := by
  refine Upper29.parent (es:=steps_25_11) (p:=page_25_11) ok_25_11 ?_
  refine Closed.cons ?_ ?_
  · exact d26_26
  exact Closed.nil _

theorem d24_0 : Dead 24 n24_0 := by
  refine Upper29.parent (es:=steps_24_0) (p:=page_24_0) ok_24_0 ?_
  refine Closed.cons ?_ ?_
  · exact d25_0
  exact Closed.nil _

theorem d24_1 : Dead 24 n24_1 := by
  refine Upper29.parent (es:=steps_24_1) (p:=page_24_1) ok_24_1 ?_
  refine Closed.cons ?_ ?_
  · exact d25_1
  exact Closed.nil _

theorem d24_2 : Dead 24 n24_2 := by
  refine Upper29.parent (es:=steps_24_2) (p:=page_24_2) ok_24_2 ?_
  refine Closed.cons ?_ ?_
  · exact d25_2
  exact Closed.nil _

theorem d24_3 : Dead 24 n24_3 := by
  refine Upper29.parent (es:=steps_24_3) (p:=page_24_3) ok_24_3 ?_
  refine Closed.cons ?_ ?_
  · exact d25_3
  exact Closed.nil _

theorem d24_4 : Dead 24 n24_4 := by
  refine Upper29.parent (es:=steps_24_4) (p:=page_24_4) ok_24_4 ?_
  refine Closed.cons ?_ ?_
  · exact d25_4
  refine Closed.cons ?_ ?_
  · exact d25_4
  refine Closed.cons ?_ ?_
  · exact d25_5
  refine Closed.cons ?_ ?_
  · exact d25_6
  exact Closed.nil _

theorem d24_5 : Dead 24 n24_5 := by
  refine Upper29.parent (es:=steps_24_5) (p:=page_24_5) ok_24_5 ?_
  refine Closed.cons ?_ ?_
  · exact d25_7
  refine Closed.cons ?_ ?_
  · exact d25_8
  refine Closed.cons ?_ ?_
  · exact d25_9
  refine Closed.cons ?_ ?_
  · exact d25_10
  exact Closed.nil _

theorem d24_6 : Dead 24 n24_6 := by
  refine Upper29.parent (es:=steps_24_6) (p:=page_24_6) ok_24_6 ?_
  refine Closed.cons ?_ ?_
  · exact d25_11
  exact Closed.nil _

theorem d23_0 : Dead 23 n23_0 := by
  refine Upper29.parent (es:=steps_23_0) (p:=page_23_0) ok_23_0 ?_
  refine Closed.cons ?_ ?_
  · exact d24_0
  exact Closed.nil _

theorem d23_1 : Dead 23 n23_1 := by
  refine Upper29.parent (es:=steps_23_1) (p:=page_23_1) ok_23_1 ?_
  refine Closed.cons ?_ ?_
  · exact d24_1
  exact Closed.nil _

theorem d23_2 : Dead 23 n23_2 := by
  refine Upper29.parent (es:=steps_23_2) (p:=page_23_2) ok_23_2 ?_
  refine Closed.cons ?_ ?_
  · exact d24_2
  exact Closed.nil _

theorem d23_3 : Dead 23 n23_3 := by
  refine Upper29.parent (es:=steps_23_3) (p:=page_23_3) ok_23_3 ?_
  refine Closed.cons ?_ ?_
  · exact d24_3
  exact Closed.nil _

theorem d23_4 : Dead 23 n23_4 := by
  refine Upper29.parent (es:=steps_23_4) (p:=page_23_4) ok_23_4 ?_
  refine Closed.cons ?_ ?_
  · exact d24_4
  refine Closed.cons ?_ ?_
  · exact d24_5
  refine Closed.cons ?_ ?_
  · exact d24_6
  exact Closed.nil _

theorem d22_0 : Dead 22 n22_0 := by
  refine Upper29.parent (es:=steps_22_0) (p:=page_22_0) ok_22_0 ?_
  exact Closed.nil _

theorem d22_1 : Dead 22 n22_1 := by
  refine Upper29.parent (es:=steps_22_1) (p:=page_22_1) ok_22_1 ?_
  refine Closed.cons ?_ ?_
  · exact d23_0
  exact Closed.nil _

theorem d22_2 : Dead 22 n22_2 := by
  refine Upper29.parent (es:=steps_22_2) (p:=page_22_2) ok_22_2 ?_
  refine Closed.cons ?_ ?_
  · exact d23_1
  exact Closed.nil _

theorem d22_3 : Dead 22 n22_3 := by
  refine Upper29.parent (es:=steps_22_3) (p:=page_22_3) ok_22_3 ?_
  refine Closed.cons ?_ ?_
  · exact d23_2
  exact Closed.nil _

theorem d22_4 : Dead 22 n22_4 := by
  refine Upper29.parent (es:=steps_22_4) (p:=page_22_4) ok_22_4 ?_
  refine Closed.cons ?_ ?_
  · exact d23_3
  refine Closed.cons ?_ ?_
  · exact d23_4
  exact Closed.nil _

theorem d21_0 : Dead 21 n21_0 := by
  refine Upper29.parent (es:=steps_21_0) (p:=page_21_0) ok_21_0 ?_
  refine Closed.cons ?_ ?_
  · exact d22_0
  exact Closed.nil _

theorem d21_1 : Dead 21 n21_1 := by
  refine Upper29.parent (es:=steps_21_1) (p:=page_21_1) ok_21_1 ?_
  refine Closed.cons ?_ ?_
  · exact d22_1
  exact Closed.nil _

theorem d21_2 : Dead 21 n21_2 := by
  refine Upper29.parent (es:=steps_21_2) (p:=page_21_2) ok_21_2 ?_
  refine Closed.cons ?_ ?_
  · exact d22_2
  exact Closed.nil _

theorem d21_3 : Dead 21 n21_3 := by
  refine Upper29.parent (es:=steps_21_3) (p:=page_21_3) ok_21_3 ?_
  refine Closed.cons ?_ ?_
  · exact d22_3
  refine Closed.cons ?_ ?_
  · exact d22_4
  exact Closed.nil _

theorem d20_0 : Dead 20 n20_0 := by
  refine Upper29.parent (es:=steps_20_0) (p:=page_20_0) ok_20_0 ?_
  exact Closed.nil _

theorem d20_1 : Dead 20 n20_1 := by
  refine Upper29.parent (es:=steps_20_1) (p:=page_20_1) ok_20_1 ?_
  refine Closed.cons ?_ ?_
  · exact d21_0
  exact Closed.nil _

theorem d20_2 : Dead 20 n20_2 := by
  refine Upper29.parent (es:=steps_20_2) (p:=page_20_2) ok_20_2 ?_
  refine Closed.cons ?_ ?_
  · exact d21_1
  exact Closed.nil _

theorem d20_3 : Dead 20 n20_3 := by
  refine Upper29.parent (es:=steps_20_3) (p:=page_20_3) ok_20_3 ?_
  refine Closed.cons ?_ ?_
  · exact d21_2
  refine Closed.cons ?_ ?_
  · exact d21_3
  exact Closed.nil _

theorem d19_0 : Dead 19 n19_0 := by
  refine Upper29.parent (es:=steps_19_0) (p:=page_19_0) ok_19_0 ?_
  refine Closed.cons ?_ ?_
  · exact d20_0
  exact Closed.nil _

theorem d19_1 : Dead 19 n19_1 := by
  refine Upper29.parent (es:=steps_19_1) (p:=page_19_1) ok_19_1 ?_
  refine Closed.cons ?_ ?_
  · exact d20_1
  exact Closed.nil _

theorem d19_2 : Dead 19 n19_2 := by
  refine Upper29.parent (es:=steps_19_2) (p:=page_19_2) ok_19_2 ?_
  refine Closed.cons ?_ ?_
  · exact d20_2
  refine Closed.cons ?_ ?_
  · exact d20_3
  exact Closed.nil _

theorem d18_0 : Dead 18 n18_0 := by
  refine Upper29.parent (es:=steps_18_0) (p:=page_18_0) ok_18_0 ?_
  exact Closed.nil _

theorem d18_1 : Dead 18 n18_1 := by
  refine Upper29.parent (es:=steps_18_1) (p:=page_18_1) ok_18_1 ?_
  refine Closed.cons ?_ ?_
  · exact d19_0
  exact Closed.nil _

theorem d18_2 : Dead 18 n18_2 := by
  refine Upper29.parent (es:=steps_18_2) (p:=page_18_2) ok_18_2 ?_
  refine Closed.cons ?_ ?_
  · exact d19_1
  refine Closed.cons ?_ ?_
  · exact d19_2
  exact Closed.nil _

theorem d17_0 : Dead 17 n17_0 := by
  refine Upper29.parent (es:=steps_17_0) (p:=page_17_0) ok_17_0 ?_
  refine Closed.cons ?_ ?_
  · exact d18_0
  exact Closed.nil _

theorem d17_1 : Dead 17 n17_1 := by
  refine Upper29.parent (es:=steps_17_1) (p:=page_17_1) ok_17_1 ?_
  refine Closed.cons ?_ ?_
  · exact d18_1
  refine Closed.cons ?_ ?_
  · exact d18_2
  exact Closed.nil _

theorem d16_0 : Dead 16 n16_0 := by
  refine Upper29.parent (es:=steps_16_0) (p:=page_16_0) ok_16_0 ?_
  exact Closed.nil _

theorem d16_1 : Dead 16 n16_1 := by
  refine Upper29.parent (es:=steps_16_1) (p:=page_16_1) ok_16_1 ?_
  refine Closed.cons ?_ ?_
  · exact d17_0
  refine Closed.cons ?_ ?_
  · exact d17_1
  exact Closed.nil _

theorem d15_0 : Dead 15 n15_0 := by
  refine Upper29.parent (es:=steps_15_0) (p:=page_15_0) ok_15_0 ?_
  exact Closed.nil _

theorem d15_1 : Dead 15 n15_1 := by
  refine Upper29.parent (es:=steps_15_1) (p:=page_15_1) ok_15_1 ?_
  refine Closed.cons ?_ ?_
  · exact d16_0
  refine Closed.cons ?_ ?_
  · exact d16_1
  exact Closed.nil _

theorem d14_0 : Dead 14 n14_0 := by
  refine Upper29.parent (es:=steps_14_0) (p:=page_14_0) ok_14_0 ?_
  exact Closed.nil _

theorem d14_1 : Dead 14 n14_1 := by
  refine Upper29.parent (es:=steps_14_1) (p:=page_14_1) ok_14_1 ?_
  refine Closed.cons ?_ ?_
  · exact d15_0
  refine Closed.cons ?_ ?_
  · exact d15_1
  exact Closed.nil _

theorem d13_0 : Dead 13 n13_0 := by
  refine Upper29.parent (es:=steps_13_0) (p:=page_13_0) ok_13_0 ?_
  exact Closed.nil _

theorem d13_1 : Dead 13 n13_1 := by
  refine Upper29.parent (es:=steps_13_1) (p:=page_13_1) ok_13_1 ?_
  refine Closed.cons ?_ ?_
  · exact d14_0
  refine Closed.cons ?_ ?_
  · exact d14_1
  exact Closed.nil _

theorem d12_0 : Dead 12 n12_0 := by
  refine Upper29.parent (es:=steps_12_0) (p:=page_12_0) ok_12_0 ?_
  exact Closed.nil _

theorem d12_1 : Dead 12 n12_1 := by
  refine Upper29.parent (es:=steps_12_1) (p:=page_12_1) ok_12_1 ?_
  refine Closed.cons ?_ ?_
  · exact d13_0
  refine Closed.cons ?_ ?_
  · exact d13_1
  exact Closed.nil _

theorem d11_0 : Dead 11 n11_0 := by
  refine Upper29.parent (es:=steps_11_0) (p:=page_11_0) ok_11_0 ?_
  exact Closed.nil _

theorem d11_1 : Dead 11 n11_1 := by
  refine Upper29.parent (es:=steps_11_1) (p:=page_11_1) ok_11_1 ?_
  refine Closed.cons ?_ ?_
  · exact d12_0
  refine Closed.cons ?_ ?_
  · exact d12_1
  exact Closed.nil _

theorem d10_0 : Dead 10 n10_0 := by
  refine Upper29.parent (es:=steps_10_0) (p:=page_10_0) ok_10_0 ?_
  exact Closed.nil _

theorem d10_1 : Dead 10 n10_1 := by
  refine Upper29.parent (es:=steps_10_1) (p:=page_10_1) ok_10_1 ?_
  refine Closed.cons ?_ ?_
  · exact d11_0
  refine Closed.cons ?_ ?_
  · exact d11_1
  exact Closed.nil _

theorem d9_0 : Dead 9 n9_0 := by
  refine Upper29.parent (es:=steps_9_0) (p:=page_9_0) ok_9_0 ?_
  exact Closed.nil _

theorem d9_1 : Dead 9 n9_1 := by
  refine Upper29.parent (es:=steps_9_1) (p:=page_9_1) ok_9_1 ?_
  exact Closed.nil _

theorem d9_2 : Dead 9 n9_2 := by
  refine Upper29.parent (es:=steps_9_2) (p:=page_9_2) ok_9_2 ?_
  refine Closed.cons ?_ ?_
  · exact d10_0
  refine Closed.cons ?_ ?_
  · exact d10_1
  exact Closed.nil _

theorem d8_0 : Dead 8 n8_0 := by
  refine Upper29.parent (es:=steps_8_0) (p:=page_8_0) ok_8_0 ?_
  exact Closed.nil _

theorem d8_1 : Dead 8 n8_1 := by
  refine Upper29.parent (es:=steps_8_1) (p:=page_8_1) ok_8_1 ?_
  refine Closed.cons ?_ ?_
  · exact d9_0
  exact Closed.nil _

theorem d8_2 : Dead 8 n8_2 := by
  refine Upper29.parent (es:=steps_8_2) (p:=page_8_2) ok_8_2 ?_
  refine Closed.cons ?_ ?_
  · exact d9_1
  refine Closed.cons ?_ ?_
  · exact d9_2
  exact Closed.nil _

theorem d7_0 : Dead 7 n7_0 := by
  refine Upper29.parent (es:=steps_7_0) (p:=page_7_0) ok_7_0 ?_
  exact Closed.nil _

theorem d7_1 : Dead 7 n7_1 := by
  refine Upper29.parent (es:=steps_7_1) (p:=page_7_1) ok_7_1 ?_
  exact Closed.nil _

theorem d7_2 : Dead 7 n7_2 := by
  refine Upper29.parent (es:=steps_7_2) (p:=page_7_2) ok_7_2 ?_
  refine Closed.cons ?_ ?_
  · exact d8_0
  exact Closed.nil _

theorem d7_3 : Dead 7 n7_3 := by
  refine Upper29.parent (es:=steps_7_3) (p:=page_7_3) ok_7_3 ?_
  refine Closed.cons ?_ ?_
  · exact d8_1
  refine Closed.cons ?_ ?_
  · exact d8_2
  exact Closed.nil _

theorem d6_0 : Dead 6 n6_0 := by
  refine Upper29.parent (es:=steps_6_0) (p:=page_6_0) ok_6_0 ?_
  exact Closed.nil _

theorem d6_1 : Dead 6 n6_1 := by
  refine Upper29.parent (es:=steps_6_1) (p:=page_6_1) ok_6_1 ?_
  refine Closed.cons ?_ ?_
  · exact d7_0
  exact Closed.nil _

theorem d6_2 : Dead 6 n6_2 := by
  refine Upper29.parent (es:=steps_6_2) (p:=page_6_2) ok_6_2 ?_
  refine Closed.cons ?_ ?_
  · exact d7_1
  exact Closed.nil _

theorem d6_3 : Dead 6 n6_3 := by
  refine Upper29.parent (es:=steps_6_3) (p:=page_6_3) ok_6_3 ?_
  refine Closed.cons ?_ ?_
  · exact d7_2
  refine Closed.cons ?_ ?_
  · exact d7_3
  exact Closed.nil _

theorem d5_0 : Dead 5 n5_0 := by
  refine Upper29.parent (es:=steps_5_0) (p:=page_5_0) ok_5_0 ?_
  refine Closed.cons ?_ ?_
  · exact d6_0
  exact Closed.nil _

theorem d5_1 : Dead 5 n5_1 := by
  refine Upper29.parent (es:=steps_5_1) (p:=page_5_1) ok_5_1 ?_
  refine Closed.cons ?_ ?_
  · exact d6_1
  exact Closed.nil _

theorem d5_2 : Dead 5 n5_2 := by
  refine Upper29.parent (es:=steps_5_2) (p:=page_5_2) ok_5_2 ?_
  refine Closed.cons ?_ ?_
  · exact d6_2
  refine Closed.cons ?_ ?_
  · exact d6_3
  exact Closed.nil _

theorem d4_0 : Dead 4 n4_0 := by
  refine Upper29.parent (es:=steps_4_0) (p:=page_4_0) ok_4_0 ?_
  exact Closed.nil _

theorem d4_1 : Dead 4 n4_1 := by
  refine Upper29.parent (es:=steps_4_1) (p:=page_4_1) ok_4_1 ?_
  refine Closed.cons ?_ ?_
  · exact d5_0
  exact Closed.nil _

theorem d4_2 : Dead 4 n4_2 := by
  refine Upper29.parent (es:=steps_4_2) (p:=page_4_2) ok_4_2 ?_
  refine Closed.cons ?_ ?_
  · exact d5_1
  refine Closed.cons ?_ ?_
  · exact d5_2
  exact Closed.nil _

theorem d3_0 : Dead 3 n3_0 := by
  refine Upper29.parent (es:=steps_3_0) (p:=page_3_0) ok_3_0 ?_
  refine Closed.cons ?_ ?_
  · exact d4_0
  exact Closed.nil _

theorem d3_1 : Dead 3 n3_1 := by
  refine Upper29.parent (es:=steps_3_1) (p:=page_3_1) ok_3_1 ?_
  refine Closed.cons ?_ ?_
  · exact d4_1
  refine Closed.cons ?_ ?_
  · exact d4_2
  exact Closed.nil _

theorem d2_0 : Dead 2 n2_0 := by
  refine Upper29.parent (es:=steps_2_0) (p:=page_2_0) ok_2_0 ?_
  exact Closed.nil _

theorem d2_1 : Dead 2 n2_1 := by
  refine Upper29.parent (es:=steps_2_1) (p:=page_2_1) ok_2_1 ?_
  refine Closed.cons ?_ ?_
  · exact d3_0
  refine Closed.cons ?_ ?_
  · exact d3_1
  exact Closed.nil _

theorem d1_0 : Dead 1 n1_0 := by
  refine Upper29.parent (es:=steps_1_0) (p:=page_1_0) ok_1_0 ?_
  refine Closed.cons ?_ ?_
  · exact d2_0
  refine Closed.cons ?_ ?_
  · exact d2_1
  exact Closed.nil _

end Upper29.Search
