import Cover.CruiseCorrect
import Cover.Packets.J139

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core6688 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(25, -1),(26, -1)],[(25, -1),(26, -1)],[(25, -1),(26, -1)],[(22, -1),(23, -1),(24, -1),(26, 1)],[(22, -1),(23, -1),(24, -1),(25, 1)]]⟩
def vol6688 : Nat := 0x631aa22019690af220d40000000000000
def omit6688 : Nat := 0x2
def hints6688 : List Hint := [0x7fffee00000013d789898585857d7d7d7d8585858585858585858585858585858585858000001a018000001a018000000f6a8000000f6a8000000f6a7ffffff23b7ffffff23b7ffffff23b7ffffff23b80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc80000007fc00000000000000010000000000000001000010910000560f0001]

theorem good6688 : p6688.checkHints (sample core6688 vol6688) omit6688 hints6688 = true := by decide +kernel

theorem pass6688 : p6688.ticks (sample core6688 vol6688) omit6688 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
