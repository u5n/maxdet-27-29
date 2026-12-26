import Cover.Packets.J000
import Cover.Sheets.H0005

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem pre0005 : p0005.head s0005 = true := by decide +kernel

theorem end0005 : p0005.tail s0005 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
