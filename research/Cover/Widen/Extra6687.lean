import Cover.Packets.J139
import Cover.Census

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def p6687wide : Packet :=
  ⟨p6687.trim, match p6687.blocks with
    | b0 :: rest => (b0.1, b0.2 ++ [(0,[])]) :: rest
    | xs => xs⟩

theorem widen6687 {s : Sheet} {n h m : Nat} (ok : p6687.census s n h m = true) :
    p6687wide.census s n h m = true := ok

end Upper29.Cover.Ends.Fast
