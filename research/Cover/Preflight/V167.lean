import Cover.DirectCorrect
import Cover.Packets.J167
import Cover.Sheets.H8016
import Cover.Sheets.H8019
import Cover.Sheets.H8027
import Cover.Sheets.H8030
import Cover.Sheets.H8037
import Cover.Sheets.H8039
import Cover.Sheets.H8051
import Cover.Sheets.H8054
import Cover.Sheets.H8057
import Cover.Sheets.H8060

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready8017 : p8017.census s8017 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end8017 : p8017.tail s8017 = true := by apply Direct.footer; decide +kernel
theorem ready8018 : p8018.census s8018 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8018 : p8018.tail s8018 = true := by apply Direct.footer; decide +kernel
theorem ready8019 : p8019.census s8019 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end8019 : p8019.tail s8019 = true := by apply Direct.footer; decide +kernel
theorem ready8021 : p8021.census s8021 3 3 7 = true := by apply Direct.header; decide +kernel
theorem end8021 : p8021.tail s8021 = true := by apply Direct.footer; decide +kernel
theorem ready8029 : p8029.census s8029 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8029 : p8029.tail s8029 = true := by apply Direct.footer; decide +kernel
theorem ready8031 : p8031.census s8031 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8031 : p8031.tail s8031 = true := by apply Direct.footer; decide +kernel
theorem ready8037 : p8037.census s8037 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8037 : p8037.tail s8037 = true := by apply Direct.footer; decide +kernel
theorem ready8039 : p8039.census s8039 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8039 : p8039.tail s8039 = true := by apply Direct.footer; decide +kernel
theorem ready8051 : p8051.census s8051 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8051 : p8051.tail s8051 = true := by apply Direct.footer; decide +kernel
theorem ready8055 : p8055.census s8055 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end8055 : p8055.tail s8055 = true := by apply Direct.footer; decide +kernel
theorem ready8057 : p8057.census s8057 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end8057 : p8057.tail s8057 = true := by apply Direct.footer; decide +kernel
theorem ready8060 : p8060.census s8060 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end8060 : p8060.tail s8060 = true := by apply Direct.footer; decide +kernel
theorem ready8062 : p8062.census s8062 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end8062 : p8062.tail s8062 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
