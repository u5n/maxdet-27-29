import Cover.Census
import Cover.Packets.J023
import Cover.Sheets.H1105
import Cover.Sheets.H1107
import Cover.Sheets.H1108
import Cover.Sheets.H1109
import Cover.Sheets.H1110
import Cover.Sheets.H1111
import Cover.Sheets.H1115
import Cover.Sheets.H1116
import Cover.Sheets.H1117
import Cover.Sheets.H1121
import Cover.Sheets.H1122
import Cover.Sheets.H1125
import Cover.Sheets.H1126
import Cover.Sheets.H1127
import Cover.Sheets.H1128
import Cover.Sheets.H1131
import Cover.Sheets.H1139
import Cover.Sheets.H1141

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1105 : p1105.census s1105 0 0 0 = true := by decide +kernel
theorem end1105 : p1105.tail s1105 = true := by decide +kernel
theorem ready1107 : p1107.census s1107 0 0 0 = true := by decide +kernel
theorem end1107 : p1107.tail s1107 = true := by decide +kernel
theorem ready1108 : p1108.census s1108 5 3 13 = true := by decide +kernel
theorem end1108 : p1108.tail s1108 = true := by decide +kernel
theorem ready1109 : p1109.census s1109 2 2 3 = true := by decide +kernel
theorem end1109 : p1109.tail s1109 = true := by decide +kernel
theorem ready1110 : p1110.census s1110 1 1 1 = true := by decide +kernel
theorem end1110 : p1110.tail s1110 = true := by decide +kernel
theorem ready1111 : p1111.census s1111 0 0 0 = true := by decide +kernel
theorem end1111 : p1111.tail s1111 = true := by decide +kernel
theorem ready1112 : p1112.census s1112 0 0 0 = true := by decide +kernel
theorem end1112 : p1112.tail s1112 = true := by decide +kernel
theorem ready1115 : p1115.census s1115 5 2 9 = true := by decide +kernel
theorem end1115 : p1115.tail s1115 = true := by decide +kernel
theorem ready1116 : p1116.census s1116 9 7 40 = true := by decide +kernel
theorem end1116 : p1116.tail s1116 = true := by decide +kernel
theorem ready1117 : p1117.census s1117 3 1 3 = true := by decide +kernel
theorem end1117 : p1117.tail s1117 = true := by decide +kernel
theorem ready1118 : p1118.census s1118 0 0 0 = true := by decide +kernel
theorem end1118 : p1118.tail s1118 = true := by decide +kernel
theorem ready1121 : p1121.census s1121 1 1 1 = true := by decide +kernel
theorem end1121 : p1121.tail s1121 = true := by decide +kernel
theorem ready1122 : p1122.census s1122 0 0 0 = true := by decide +kernel
theorem end1122 : p1122.tail s1122 = true := by decide +kernel
theorem ready1125 : p1125.census s1125 2 2 4 = true := by decide +kernel
theorem end1125 : p1125.tail s1125 = true := by decide +kernel
theorem ready1126 : p1126.census s1126 0 0 0 = true := by decide +kernel
theorem end1126 : p1126.tail s1126 = true := by decide +kernel
theorem ready1127 : p1127.census s1127 3 1 3 = true := by decide +kernel
theorem end1127 : p1127.tail s1127 = true := by decide +kernel
theorem ready1128 : p1128.census s1128 1 1 1 = true := by decide +kernel
theorem end1128 : p1128.tail s1128 = true := by decide +kernel
theorem ready1131 : p1131.census s1131 1 1 1 = true := by decide +kernel
theorem end1131 : p1131.tail s1131 = true := by decide +kernel
theorem ready1139 : p1139.census s1139 0 0 0 = true := by decide +kernel
theorem end1139 : p1139.tail s1139 = true := by decide +kernel
theorem ready1142 : p1142.census s1142 0 0 0 = true := by decide +kernel
theorem end1142 : p1142.tail s1142 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
