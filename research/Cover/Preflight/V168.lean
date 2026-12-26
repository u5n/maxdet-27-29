import Cover.DirectCorrect
import Cover.Packets.J168
import Cover.Sheets.H8069

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready8070 : p8070.census s8070 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end8070 : p8070.tail s8070 = true := by apply Direct.footer; decide +kernel

end Upper29.Cover.Ends.Fast
