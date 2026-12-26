import Cover.Packets.J140
import Cover.Census

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def p6730wide : Packet :=
  ⟨p6730.trim, match p6730.blocks with
    | b0 :: b1 :: b2 :: rest => (b0.1, b0.2 ++ [(0,[]), (1,[]), (2,[])]) :: (b1.1, b1.2 ++ [(2,[])]) :: (b2.1, b2.2 ++ [(1,[])]) :: rest
    | xs => xs⟩

theorem widen6730 {s : Sheet} {n h m : Nat} (ok : p6730.census s n h m = true) :
    p6730wide.census s n h m = true := ok

end Upper29.Cover.Ends.Fast
