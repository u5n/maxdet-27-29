import Cover.Packets.J142
import Cover.Census

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

noncomputable def p6855wide : Packet :=
  ⟨p6855.trim, match p6855.blocks with
    | b0 :: rest => (b0.1, b0.2 ++ [(0,[])]) :: rest
    | xs => xs⟩

theorem widen6855 {s : Sheet} {n h m : Nat} (ok : p6855.census s n h m = true) :
    p6855wide.census s n h m = true := ok

end Upper29.Cover.Ends.Fast
