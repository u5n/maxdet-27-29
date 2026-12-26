import Cover.Packets.J139
import Cover.Census

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def p6680wide : Packet :=
  ⟨p6680.trim, match p6680.blocks with
    | b0 :: b1 :: rest => (b0.1, b0.2 ++ [(0,[]), (1,[])]) :: (b1.1, b1.2 ++ [(0,[]), (1,[])]) :: rest
    | xs => xs⟩

theorem widen6680 {s : Sheet} {n h m : Nat} (ok : p6680.census s n h m = true) :
    p6680wide.census s n h m = true := ok

end Upper29.Cover.Ends.Fast
