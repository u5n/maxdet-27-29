import Cover.Deck
import Global29.Matching
import Global29.SchurCases
import Cover.Sheets.H0000
import Cover.Sheets.H0001
import Cover.Sheets.H0002
import Cover.Sheets.H0003
import Cover.Sheets.H0004
import Cover.Sheets.H0005
import Cover.Sheets.H0006
import Cover.Sheets.H0007
import Cover.Sheets.H0009
import Cover.Sheets.H0010
import Cover.Sheets.H0012
import Cover.Sheets.H0013
import Cover.Sheets.H0014
import Cover.Sheets.H0015
import Cover.Sheets.H0016
import Cover.Sheets.H0017
import Cover.Sheets.H0018
import Cover.Sheets.H0019
import Cover.Sheets.H0020
import Cover.Sheets.H0021
import Cover.Sheets.H0022
import Cover.Sheets.H0023
import Cover.Sheets.H0024
import Cover.Sheets.H0025
import Cover.Sheets.H0026
import Cover.Sheets.H0027
import Cover.Sheets.H0028
import Cover.Sheets.H0029
import Cover.Sheets.H0030
import Cover.Sheets.H0031
import Cover.Sheets.H0032
import Cover.Sheets.H0033
import Cover.Sheets.H0034
import Cover.Sheets.H0035
import Cover.Sheets.H0036
import Cover.Sheets.H0037
import Cover.Sheets.H0038
import Cover.Sheets.H0039
import Cover.Sheets.H0040
import Cover.Sheets.H0042
import Cover.Sheets.H0045
import Cover.Sheets.H0046
import Cover.Sheets.H0047
import Cover.Sheets.H0049
import Cover.Sheets.H0050
import Cover.Sheets.H0052
import Cover.Sheets.H0053
import Cover.Sheets.H0054
import Cover.Sheets.H0055
import Cover.Sheets.H0056
import Cover.Sheets.H0057
import Cover.Sheets.H0058
import Cover.Sheets.H0059
import Cover.Sheets.H0060
import Cover.Sheets.H0061
import Cover.Sheets.H0062
import Cover.Sheets.H0063
import Cover.Sheets.H0064
import Cover.Sheets.H0065
import Cover.Sheets.H0066
import Cover.Sheets.H0067
import Cover.Sheets.H0068
import Cover.Sheets.H0069
import Cover.Sheets.H0070
import Cover.Sheets.H0071
import Cover.Sheets.H0072
import Cover.Sheets.H0073
import Cover.Sheets.H0074
import Cover.Sheets.H0075
import Cover.Sheets.H0076
import Cover.Sheets.H0078
import Cover.Sheets.H0080
import Cover.Sheets.H0081
import Cover.Sheets.H0082
import Cover.Sheets.H0083
import Cover.Sheets.H0084
import Cover.Sheets.H0085
import Cover.Sheets.H0086
import Cover.Sheets.H0087
import Cover.Sheets.H0088
import Cover.Sheets.H0089
import Cover.Sheets.H0090
import Cover.Sheets.H0091
import Cover.Sheets.H0094
import Cover.Sheets.H0095

namespace Upper29.Cover.Ends
open Global29
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

noncomputable def job0000 : Deck 0 1 := Deck.noWord s0000_ok rfl
noncomputable def job0001 : Deck 1 2 := Deck.noWord s0001_ok rfl
noncomputable def job0002 : Deck 2 3 := Deck.noWord s0002_ok rfl
noncomputable def job0003 : Deck 3 4 := Deck.noWord s0003_ok rfl
noncomputable def job0004 : Deck 4 5 := Deck.noWord s0004_ok rfl
noncomputable def job0005 : Deck 5 6 := Deck.entry s0005_ok 20 rfl
noncomputable def job0006 : Deck 6 7 := Deck.noWord s0006_ok rfl
noncomputable def job0007 : Deck 7 8 := Deck.entry s0007_ok 458 rfl
noncomputable def job0008 : Deck 8 9 := Deck.reject (k:=8) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject8 c mx place big).elim)
noncomputable def job0009 : Deck 9 10 := Deck.noWord s0009_ok rfl
noncomputable def job0010 : Deck 10 11 := Deck.noWord s0010_ok rfl
noncomputable def job0011 : Deck 11 12 := Deck.reject (k:=11) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject11 c mx place big).elim)
noncomputable def job0012 : Deck 12 13 := Deck.noWord s0012_ok rfl
noncomputable def job0013 : Deck 13 14 := Deck.noWord s0013_ok rfl
noncomputable def job0014 : Deck 14 15 := Deck.noWord s0014_ok rfl
noncomputable def job0015 : Deck 15 16 := Deck.noWord s0015_ok rfl
noncomputable def job0016 : Deck 16 17 := Deck.noWord s0016_ok rfl
noncomputable def job0017 : Deck 17 18 := Deck.noWord s0017_ok rfl
noncomputable def job0018 : Deck 18 19 := Deck.noWord s0018_ok rfl
noncomputable def job0019 : Deck 19 20 := Deck.noWord s0019_ok rfl
noncomputable def job0020 : Deck 20 21 := Deck.noWord s0020_ok rfl
noncomputable def job0021 : Deck 21 22 := Deck.entry s0021_ok 1 rfl
noncomputable def job0022 : Deck 22 23 := Deck.noWord s0022_ok rfl
noncomputable def job0023 : Deck 23 24 := Deck.noWord s0023_ok rfl
noncomputable def job0024 : Deck 24 25 := Deck.noWord s0024_ok rfl
noncomputable def job0025 : Deck 25 26 := Deck.noWord s0025_ok rfl
noncomputable def job0026 : Deck 26 27 := Deck.entry s0026_ok 1 rfl
noncomputable def job0027 : Deck 27 28 := Deck.noWord s0027_ok rfl
noncomputable def job0028 : Deck 28 29 := Deck.entry s0028_ok 1 rfl
noncomputable def job0029 : Deck 29 30 := Deck.entry s0029_ok 1 rfl
noncomputable def job0030 : Deck 30 31 := Deck.noWord s0030_ok rfl
noncomputable def job0031 : Deck 31 32 := Deck.noWord s0031_ok rfl
noncomputable def job0032 : Deck 32 33 := Deck.noWord s0032_ok rfl
noncomputable def job0033 : Deck 33 34 := Deck.noWord s0033_ok rfl
noncomputable def job0034 : Deck 34 35 := Deck.noWord s0034_ok rfl
noncomputable def job0035 : Deck 35 36 := Deck.noWord s0035_ok rfl
noncomputable def job0036 : Deck 36 37 := Deck.entry s0036_ok 2 rfl
noncomputable def job0037 : Deck 37 38 := Deck.entry s0037_ok 990 rfl
noncomputable def job0038 : Deck 38 39 := Deck.entry s0038_ok 3 rfl
noncomputable def job0039 : Deck 39 40 := Deck.noWord s0039_ok rfl
noncomputable def job0040 : Deck 40 41 := Deck.entry s0040_ok 4 rfl
noncomputable def job0041 : Deck 41 42 := Deck.reject (k:=41) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject41 c mx place big).elim)
noncomputable def job0042 : Deck 42 43 := Deck.entry s0042_ok 85 rfl
noncomputable def job0043 : Deck 43 44 := Deck.reject (k:=43) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject43 c mx place big).elim)
noncomputable def job0044 : Deck 44 45 := Deck.reject (k:=44) (by intro X R w i j sx fit c big mx place pair; exact (Matching.reject44 sx c place).elim)
noncomputable def job0045 : Deck 45 46 := Deck.entry s0045_ok 511 rfl
noncomputable def job0046 : Deck 46 47 := Deck.entry s0046_ok 220 rfl
noncomputable def job0047 : Deck 47 48 := Deck.entry s0047_ok 382 rfl
noncomputable def job0048 : Deck 48 49 := Deck.reject (k:=48) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject48 c mx place big).elim)
noncomputable def job0049 : Deck 49 50 := Deck.noWord s0049_ok rfl
noncomputable def job0050 : Deck 50 51 := Deck.noWord s0050_ok rfl
noncomputable def job0051 : Deck 51 52 := Deck.reject (k:=51) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject51 c mx place big).elim)
noncomputable def job0052 : Deck 52 53 := Deck.noWord s0052_ok rfl
noncomputable def job0053 : Deck 53 54 := Deck.entry s0053_ok 18 rfl
noncomputable def job0054 : Deck 54 55 := Deck.noWord s0054_ok rfl
noncomputable def job0055 : Deck 55 56 := Deck.noWord s0055_ok rfl
noncomputable def job0056 : Deck 56 57 := Deck.noWord s0056_ok rfl
noncomputable def job0057 : Deck 57 58 := Deck.noWord s0057_ok rfl
noncomputable def job0058 : Deck 58 59 := Deck.entry s0058_ok 289 rfl
noncomputable def job0059 : Deck 59 60 := Deck.entry s0059_ok 1870 rfl
noncomputable def job0060 : Deck 60 61 := Deck.noWord s0060_ok rfl
noncomputable def job0061 : Deck 61 62 := Deck.noWord s0061_ok rfl
noncomputable def job0062 : Deck 62 63 := Deck.noWord s0062_ok rfl
noncomputable def job0063 : Deck 63 64 := Deck.noWord s0063_ok rfl
noncomputable def job0064 : Deck 64 65 := Deck.noWord s0064_ok rfl
noncomputable def job0065 : Deck 65 66 := Deck.noWord s0065_ok rfl
noncomputable def job0066 : Deck 66 67 := Deck.entry s0066_ok 2 rfl
noncomputable def job0067 : Deck 67 68 := Deck.noWord s0067_ok rfl
noncomputable def job0068 : Deck 68 69 := Deck.noWord s0068_ok rfl
noncomputable def job0069 : Deck 69 70 := Deck.noWord s0069_ok rfl
noncomputable def job0070 : Deck 70 71 := Deck.noWord s0070_ok rfl
noncomputable def job0071 : Deck 71 72 := Deck.noWord s0071_ok rfl
noncomputable def job0072 : Deck 72 73 := Deck.noWord s0072_ok rfl
noncomputable def job0073 : Deck 73 74 := Deck.entry s0073_ok 1 rfl
noncomputable def job0074 : Deck 74 75 := Deck.noWord s0074_ok rfl
noncomputable def job0075 : Deck 75 76 := Deck.noWord s0075_ok rfl
noncomputable def job0076 : Deck 76 77 := Deck.noWord s0076_ok rfl
noncomputable def job0077 : Deck 77 78 := Deck.noWord s0077_ok rfl
noncomputable def job0078 : Deck 78 79 := Deck.noWord s0078_ok rfl
noncomputable def job0079 : Deck 79 80 := Deck.noWord s0079_ok rfl
noncomputable def job0080 : Deck 80 81 := Deck.noWord s0080_ok rfl
noncomputable def job0081 : Deck 81 82 := Deck.noWord s0081_ok rfl
noncomputable def job0082 : Deck 82 83 := Deck.noWord s0082_ok rfl
noncomputable def job0083 : Deck 83 84 := Deck.noWord s0083_ok rfl
noncomputable def job0084 : Deck 84 85 := Deck.noWord s0084_ok rfl
noncomputable def job0085 : Deck 85 86 := Deck.noWord s0085_ok rfl
noncomputable def job0086 : Deck 86 87 := Deck.noWord s0086_ok rfl
noncomputable def job0087 : Deck 87 88 := Deck.noWord s0087_ok rfl
noncomputable def job0088 : Deck 88 89 := Deck.noWord s0088_ok rfl
noncomputable def job0089 : Deck 89 90 := Deck.noWord s0089_ok rfl
noncomputable def job0090 : Deck 90 91 := Deck.noWord s0090_ok rfl
noncomputable def job0091 : Deck 91 92 := Deck.noWord s0091_ok rfl
noncomputable def job0092 : Deck 92 93 := Deck.reject (k:=92) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject92 c mx place big).elim)
noncomputable def job0093 : Deck 93 94 := Deck.reject (k:=93) (by intro X R w i j sx fit c big mx place pair; exact (Schur.reject93 c mx place big).elim)
noncomputable def job0094 : Deck 94 95 := Deck.noWord s0094_ok rfl
noncomputable def job0095 : Deck 95 96 := Deck.entry s0095_ok 678 rfl

noncomputable def deck000 : Deck 0 96 :=
  (Deck.merge (Deck.merge (Deck.merge (Deck.merge (Deck.merge (Deck.merge job0000 (Deck.merge job0001 job0002)) (Deck.merge job0003 (Deck.merge job0004 job0005))) (Deck.merge (Deck.merge job0006 (Deck.merge job0007 job0008)) (Deck.merge job0009 (Deck.merge job0010 job0011)))) (Deck.merge (Deck.merge (Deck.merge job0012 (Deck.merge job0013 job0014)) (Deck.merge job0015 (Deck.merge job0016 job0017))) (Deck.merge (Deck.merge job0018 (Deck.merge job0019 job0020)) (Deck.merge job0021 (Deck.merge job0022 job0023))))) (Deck.merge (Deck.merge (Deck.merge (Deck.merge job0024 (Deck.merge job0025 job0026)) (Deck.merge job0027 (Deck.merge job0028 job0029))) (Deck.merge (Deck.merge job0030 (Deck.merge job0031 job0032)) (Deck.merge job0033 (Deck.merge job0034 job0035)))) (Deck.merge (Deck.merge (Deck.merge job0036 (Deck.merge job0037 job0038)) (Deck.merge job0039 (Deck.merge job0040 job0041))) (Deck.merge (Deck.merge job0042 (Deck.merge job0043 job0044)) (Deck.merge job0045 (Deck.merge job0046 job0047)))))) (Deck.merge (Deck.merge (Deck.merge (Deck.merge (Deck.merge job0048 (Deck.merge job0049 job0050)) (Deck.merge job0051 (Deck.merge job0052 job0053))) (Deck.merge (Deck.merge job0054 (Deck.merge job0055 job0056)) (Deck.merge job0057 (Deck.merge job0058 job0059)))) (Deck.merge (Deck.merge (Deck.merge job0060 (Deck.merge job0061 job0062)) (Deck.merge job0063 (Deck.merge job0064 job0065))) (Deck.merge (Deck.merge job0066 (Deck.merge job0067 job0068)) (Deck.merge job0069 (Deck.merge job0070 job0071))))) (Deck.merge (Deck.merge (Deck.merge (Deck.merge job0072 (Deck.merge job0073 job0074)) (Deck.merge job0075 (Deck.merge job0076 job0077))) (Deck.merge (Deck.merge job0078 (Deck.merge job0079 job0080)) (Deck.merge job0081 (Deck.merge job0082 job0083)))) (Deck.merge (Deck.merge (Deck.merge job0084 (Deck.merge job0085 job0086)) (Deck.merge job0087 (Deck.merge job0088 job0089))) (Deck.merge (Deck.merge job0090 (Deck.merge job0091 job0092)) (Deck.merge job0093 (Deck.merge job0094 job0095)))))))

end Upper29.Cover.Ends
