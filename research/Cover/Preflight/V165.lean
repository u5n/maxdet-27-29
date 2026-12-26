import Cover.DirectCorrect
import Cover.Packets.J165
import Cover.Sheets.H7920
import Cover.Sheets.H7922
import Cover.Sheets.H7926
import Cover.Sheets.H7929
import Cover.Sheets.H7935
import Cover.Sheets.H7940
import Cover.Sheets.H7958
import Cover.Sheets.H7960
import Cover.Sheets.H7965
import Cover.Sheets.H7967

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready7920 : p7920.census s7920 4 4 16 = true := by apply Direct.header; decide +kernel
theorem end7920 : p7920.tail s7920 = true := by apply Direct.footer; decide +kernel
theorem ready7921 : p7921.census s7921 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7921 : p7921.tail s7921 = true := by apply Direct.footer; decide +kernel
theorem ready7923 : p7923.census s7923 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end7923 : p7923.tail s7923 = true := by apply Direct.footer; decide +kernel
theorem ready7924 : p7924.census s7924 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end7924 : p7924.tail s7924 = true := by apply Direct.footer; decide +kernel
theorem ready7926 : p7926.census s7926 11 5 41 = true := by apply Direct.header; decide +kernel
theorem end7926 : p7926.tail s7926 = true := by apply Direct.footer; decide +kernel
theorem ready7929 : p7929.census s7929 10 1 10 = true := by apply Direct.header; decide +kernel
theorem end7929 : p7929.tail s7929 = true := by apply Direct.footer; decide +kernel
theorem ready7935 : p7935.census s7935 8 8 52 = true := by apply Direct.header; decide +kernel
theorem end7935 : p7935.tail s7935 = true := by apply Direct.footer; decide +kernel
theorem ready7940 : p7940.census s7940 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7940 : p7940.tail s7940 = true := by apply Direct.footer; decide +kernel
theorem ready7958 : p7958.census s7958 2 2 4 = true := by apply Direct.header; decide +kernel
theorem end7958 : p7958.tail s7958 = true := by apply Direct.footer; decide +kernel
theorem ready7959 : p7959.census s7959 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7959 : p7959.tail s7959 = true := by apply Direct.footer; decide +kernel
theorem ready7960 : p7960.census s7960 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end7960 : p7960.tail s7960 = true := by apply Direct.footer; decide +kernel
theorem ready7961 : p7961.census s7961 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7961 : p7961.tail s7961 = true := by apply Direct.footer; decide +kernel
theorem ready7965 : p7965.census s7965 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7965 : p7965.tail s7965 = true := by apply Direct.footer; decide +kernel
theorem ready7966 : p7966.census s7966 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7966 : p7966.tail s7966 = true := by apply Direct.footer; decide +kernel
theorem ready7967 : p7967.census s7967 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7967 : p7967.tail s7967 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
