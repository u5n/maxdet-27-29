import Cover.Packets.J006
import Cover.Sheets.H0314

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem pre0314 : p0314.head s0314 = true := by decide +kernel

theorem end0314 : p0314.tail s0314 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
