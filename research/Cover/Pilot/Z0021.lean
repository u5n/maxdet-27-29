import Cover.Packets.J000
import Cover.Sheets.H0021

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem pre0021 : p0021.head s0021 = true := by decide +kernel

theorem end0021 : p0021.tail s0021 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
