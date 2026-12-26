import Cover.Packets.J130
import Cover.Census

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def p6255wide : Packet :=
  ⟨p6255.trim, match p6255.blocks with
    | b0 :: rest => (b0.1, b0.2 ++ [(0,[]), (3,[])]) :: rest
    | xs => xs⟩

theorem widen6255 {s : Sheet} {n h m : Nat} (ok : p6255.census s n h m = true) :
    p6255wide.census s n h m = true := ok

end Upper29.Cover.Ends.Fast
