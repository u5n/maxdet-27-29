import Cover.Subtask
import Cover.Packets.J142

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core6818 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(24, -1),(26, 1)],[(24, -1),(26, 1)],[(22, -1),(23, -1),(25, 1)],[(24, 1),(26, -1)],[(22, 1),(23, 1),(25, -1)]]⟩
def vol6818 : Nat := 0x6006cef18fba87c6c4ff0000000000000
def omit6818 : Nat := 0x8c
def hints6818 : List Hint := [0x80000a00000001bd85857d7d91818181818181818181818181818181818181818179798000000e2280000014ba7ffffff5d87fffffef408000003b5880000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd80000001fd7fffffe3347fffffe3340000000000000001000000000000000100003aba00006ae10002,0x800006000000010b877b87778373737f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f8000001ddb7ffffff00d8000001da67fffffe0938000000e3b7fffffd17c7fffffd17c7fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff247fffffff240000000000000001000000000000000100003aba00006ae10003,0x80000e000000191b7d798575898585857d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7fffffe3437fffffc7828000003af27fffffc22180000056b38000002f548000002f548000002f547fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17fffffeee17ffffa0000001cef7d758579718585857d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7d7ffffff9cb7fffffb2558000002b8a7fffffdefa7fffff9dfb800000332a800000332a800000332a7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b7ffffff22b0000000000000001000000100000001700000446000009430007]

theorem good6818 : p6818.checkHints (sample core6818 vol6818) omit6818 hints6818 = true := by decide +kernel

theorem pass6818 : p6818.ticks (sample core6818 vol6818) omit6818 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
