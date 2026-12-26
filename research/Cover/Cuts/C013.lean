import Cover.Filters.Q0208
import Cover.Filters.Q0209
import Cover.Filters.Q0210
import Cover.Filters.Q0211
import Cover.Filters.Q0212
import Cover.Filters.Q0213
import Cover.Filters.Q0214
import Cover.Filters.Q0215
import Cover.Filters.Q0216
import Cover.Filters.Q0217
import Cover.Filters.Q0218
import Cover.Filters.Q0219
import Cover.Filters.Q0220
import Cover.Filters.Q0221
import Cover.Filters.Q0222
import Cover.Filters.Q0223
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0208 : Retain bank27 fit27 27 26624 128 := (Retain.merge (Retain.merge (rank_slice pass26624) (rank_slice pass26656)) (Retain.merge (rank_slice pass26688) (rank_slice pass26720)))
theorem part0209 : Retain bank27 fit27 27 26752 128 := (Retain.merge (Retain.merge (rank_slice pass26752) (rank_slice pass26784)) (Retain.merge (rank_slice pass26816) (rank_slice pass26848)))
theorem part0210 : Retain bank27 fit27 27 26880 128 := (Retain.merge (Retain.merge (rank_slice pass26880) (rank_slice pass26912)) (Retain.merge (rank_slice pass26944) (rank_slice pass26976)))
theorem part0211 : Retain bank27 fit27 27 27008 128 := (Retain.merge (Retain.merge (rank_slice pass27008) (rank_slice pass27040)) (Retain.merge (rank_slice pass27072) (rank_slice pass27104)))
theorem part0212 : Retain bank27 fit27 27 27136 128 := (Retain.merge (Retain.merge (rank_slice pass27136) (rank_slice pass27168)) (Retain.merge (rank_slice pass27200) (rank_slice pass27232)))
theorem part0213 : Retain bank27 fit27 27 27264 128 := (Retain.merge (Retain.merge (rank_slice pass27264) (rank_slice pass27296)) (Retain.merge (rank_slice pass27328) (rank_slice pass27360)))
theorem part0214 : Retain bank27 fit27 27 27392 128 := (Retain.merge (Retain.merge (rank_slice pass27392) (rank_slice pass27424)) (Retain.merge (rank_slice pass27456) (rank_slice pass27488)))
theorem part0215 : Retain bank27 fit27 27 27520 128 := (Retain.merge (Retain.merge (rank_slice pass27520) (rank_slice pass27552)) (Retain.merge (rank_slice pass27584) (rank_slice pass27616)))
theorem part0216 : Retain bank27 fit27 27 27648 128 := (Retain.merge (Retain.merge (rank_slice pass27648) (rank_slice pass27680)) (Retain.merge (rank_slice pass27712) (rank_slice pass27744)))
theorem part0217 : Retain bank27 fit27 27 27776 128 := (Retain.merge (Retain.merge (rank_slice pass27776) (rank_slice pass27808)) (Retain.merge (rank_slice pass27840) (rank_slice pass27872)))
theorem part0218 : Retain bank27 fit27 27 27904 128 := (Retain.merge (Retain.merge (rank_slice pass27904) (rank_slice pass27936)) (Retain.merge (rank_slice pass27968) (rank_slice pass28000)))
theorem part0219 : Retain bank27 fit27 27 28032 128 := (Retain.merge (Retain.merge (rank_slice pass28032) (rank_slice pass28064)) (Retain.merge (rank_slice pass28096) (rank_slice pass28128)))
theorem part0220 : Retain bank27 fit27 27 28160 128 := (Retain.merge (Retain.merge (rank_slice pass28160) (rank_slice pass28192)) (Retain.merge (rank_slice pass28224) (rank_slice pass28256)))
theorem part0221 : Retain bank27 fit27 27 28288 128 := (Retain.merge (Retain.merge (rank_slice pass28288) (rank_slice pass28320)) (Retain.merge (rank_slice pass28352) (rank_slice pass28384)))
theorem part0222 : Retain bank27 fit27 27 28416 128 := (Retain.merge (Retain.merge (rank_slice pass28416) (Retain.merge (rank_slice pass28448) (checked pass28469))) (Retain.merge (rank_slice pass28470) (Retain.merge (rank_slice pass28502) (rank_slice pass28534))))
theorem part0223 : Retain bank27 fit27 27 28544 128 := (Retain.merge (Retain.merge (rank_slice pass28544) (rank_slice pass28576)) (Retain.merge (rank_slice pass28608) (rank_slice pass28640)))

theorem group013 : Retain bank27 fit27 27 26624 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0208 part0209) (Retain.merge part0210 part0211)) (Retain.merge (Retain.merge part0212 part0213) (Retain.merge part0214 part0215))) (Retain.merge (Retain.merge (Retain.merge part0216 part0217) (Retain.merge part0218 part0219)) (Retain.merge (Retain.merge part0220 part0221) (Retain.merge part0222 part0223))))

end Upper29.Cover.Filter
