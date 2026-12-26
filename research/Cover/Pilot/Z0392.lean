import Cover.Packets.J008
import Cover.Sheets.H0392

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem pre0392 : p0392.head s0392 = true := by decide +kernel

theorem end0392 : p0392.tail s0392 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
