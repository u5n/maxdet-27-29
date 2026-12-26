import Cover.Filters.Q0224
import Cover.Filters.Q0225
import Cover.Filters.Q0226
import Cover.Filters.Q0227
import Cover.Filters.Q0228
import Cover.Filters.Q0229
import Cover.Filters.Q0230
import Cover.Filters.Q0231
import Cover.Filters.Q0232
import Cover.Filters.Q0233
import Cover.Filters.Q0234
import Cover.Filters.Q0235
import Cover.Filters.Q0236
import Cover.Filters.Q0237
import Cover.Filters.Q0238
import Cover.Filters.Q0239
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0224 : Retain bank27 fit27 27 28672 128 := (Retain.merge (Retain.merge (rank_slice pass28672) (rank_slice pass28704)) (Retain.merge (rank_slice pass28736) (rank_slice pass28768)))
theorem part0225 : Retain bank27 fit27 27 28800 128 := (Retain.merge (Retain.merge (rank_slice pass28800) (rank_slice pass28832)) (Retain.merge (rank_slice pass28864) (rank_slice pass28896)))
theorem part0226 : Retain bank27 fit27 27 28928 128 := (Retain.merge (Retain.merge (rank_slice pass28928) (rank_slice pass28960)) (Retain.merge (rank_slice pass28992) (rank_slice pass29024)))
theorem part0227 : Retain bank27 fit27 27 29056 128 := (Retain.merge (Retain.merge (rank_slice pass29056) (rank_slice pass29088)) (Retain.merge (rank_slice pass29120) (rank_slice pass29152)))
theorem part0228 : Retain bank27 fit27 27 29184 128 := (Retain.merge (Retain.merge (rank_slice pass29184) (Retain.merge (rank_slice pass29216) (checked pass29224))) (Retain.merge (rank_slice pass29225) (Retain.merge (rank_slice pass29257) (rank_slice pass29289))))
theorem part0229 : Retain bank27 fit27 27 29312 128 := (Retain.merge (Retain.merge (rank_slice pass29312) (rank_slice pass29344)) (Retain.merge (rank_slice pass29376) (rank_slice pass29408)))
theorem part0230 : Retain bank27 fit27 27 29440 128 := (Retain.merge (Retain.merge (rank_slice pass29440) (rank_slice pass29472)) (Retain.merge (rank_slice pass29504) (rank_slice pass29536)))
theorem part0231 : Retain bank27 fit27 27 29568 128 := (Retain.merge (Retain.merge (rank_slice pass29568) (rank_slice pass29600)) (Retain.merge (rank_slice pass29632) (rank_slice pass29664)))
theorem part0232 : Retain bank27 fit27 27 29696 128 := (Retain.merge (Retain.merge (rank_slice pass29696) (rank_slice pass29728)) (Retain.merge (rank_slice pass29760) (rank_slice pass29792)))
theorem part0233 : Retain bank27 fit27 27 29824 128 := (Retain.merge (Retain.merge (rank_slice pass29824) (rank_slice pass29856)) (Retain.merge (rank_slice pass29888) (rank_slice pass29920)))
theorem part0234 : Retain bank27 fit27 27 29952 128 := (Retain.merge (Retain.merge (rank_slice pass29952) (Retain.merge (checked pass29963) (rank_slice pass29964))) (Retain.merge (rank_slice pass29996) (Retain.merge (rank_slice pass30028) (rank_slice pass30060))))
theorem part0235 : Retain bank27 fit27 27 30080 128 := (Retain.merge (Retain.merge (rank_slice pass30080) (rank_slice pass30112)) (Retain.merge (rank_slice pass30144) (rank_slice pass30176)))
theorem part0236 : Retain bank27 fit27 27 30208 128 := (Retain.merge (Retain.merge (rank_slice pass30208) (rank_slice pass30240)) (Retain.merge (rank_slice pass30272) (rank_slice pass30304)))
theorem part0237 : Retain bank27 fit27 27 30336 128 := (Retain.merge (Retain.merge (rank_slice pass30336) (rank_slice pass30368)) (Retain.merge (rank_slice pass30400) (rank_slice pass30432)))
theorem part0238 : Retain bank27 fit27 27 30464 128 := (Retain.merge (Retain.merge (rank_slice pass30464) (rank_slice pass30496)) (Retain.merge (rank_slice pass30528) (rank_slice pass30560)))
theorem part0239 : Retain bank27 fit27 27 30592 128 := (Retain.merge (Retain.merge (rank_slice pass30592) (rank_slice pass30624)) (Retain.merge (rank_slice pass30656) (rank_slice pass30688)))

theorem group014 : Retain bank27 fit27 27 28672 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0224 part0225) (Retain.merge part0226 part0227)) (Retain.merge (Retain.merge part0228 part0229) (Retain.merge part0230 part0231))) (Retain.merge (Retain.merge (Retain.merge part0232 part0233) (Retain.merge part0234 part0235)) (Retain.merge (Retain.merge part0236 part0237) (Retain.merge part0238 part0239))))

end Upper29.Cover.Filter
