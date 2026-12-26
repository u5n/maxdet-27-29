import Cover.Filters.Q0240
import Cover.Filters.Q0241
import Cover.Filters.Q0242
import Cover.Filters.Q0243
import Cover.Filters.Q0244
import Cover.Filters.Q0245
import Cover.Filters.Q0246
import Cover.Filters.Q0247
import Cover.Filters.Q0248
import Cover.Filters.Q0249
import Cover.Filters.Q0250
import Cover.Filters.Q0251
import Cover.Filters.Q0252
import Cover.Filters.Q0253
import Cover.Filters.Q0254
import Cover.Filters.Q0255
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0240 : Retain bank27 fit27 27 30720 128 := (Retain.merge (Retain.merge (rank_slice pass30720) (rank_slice pass30752)) (Retain.merge (rank_slice pass30784) (rank_slice pass30816)))
theorem part0241 : Retain bank27 fit27 27 30848 128 := (Retain.merge (Retain.merge (rank_slice pass30848) (rank_slice pass30880)) (Retain.merge (rank_slice pass30912) (rank_slice pass30944)))
theorem part0242 : Retain bank27 fit27 27 30976 128 := (Retain.merge (Retain.merge (rank_slice pass30976) (rank_slice pass31008)) (Retain.merge (rank_slice pass31040) (rank_slice pass31072)))
theorem part0243 : Retain bank27 fit27 27 31104 128 := (Retain.merge (Retain.merge (rank_slice pass31104) (rank_slice pass31136)) (Retain.merge (rank_slice pass31168) (rank_slice pass31200)))
theorem part0244 : Retain bank27 fit27 27 31232 128 := (Retain.merge (Retain.merge (rank_slice pass31232) (rank_slice pass31264)) (Retain.merge (rank_slice pass31296) (rank_slice pass31328)))
theorem part0245 : Retain bank27 fit27 27 31360 128 := (Retain.merge (Retain.merge (rank_slice pass31360) (rank_slice pass31392)) (Retain.merge (rank_slice pass31424) (rank_slice pass31456)))
theorem part0246 : Retain bank27 fit27 27 31488 128 := (Retain.merge (Retain.merge (rank_slice pass31488) (rank_slice pass31520)) (Retain.merge (rank_slice pass31552) (rank_slice pass31584)))
theorem part0247 : Retain bank27 fit27 27 31616 128 := (Retain.merge (Retain.merge (rank_slice pass31616) (rank_slice pass31648)) (Retain.merge (rank_slice pass31680) (rank_slice pass31712)))
theorem part0248 : Retain bank27 fit27 27 31744 128 := (Retain.merge (Retain.merge (rank_slice pass31744) (rank_slice pass31776)) (Retain.merge (rank_slice pass31808) (rank_slice pass31840)))
theorem part0249 : Retain bank27 fit27 27 31872 128 := (Retain.merge (Retain.merge (rank_slice pass31872) (rank_slice pass31904)) (Retain.merge (rank_slice pass31936) (rank_slice pass31968)))
theorem part0250 : Retain bank27 fit27 27 32000 128 := (Retain.merge (Retain.merge (rank_slice pass32000) (rank_slice pass32032)) (Retain.merge (rank_slice pass32064) (rank_slice pass32096)))
theorem part0251 : Retain bank27 fit27 27 32128 128 := (Retain.merge (Retain.merge (rank_slice pass32128) (rank_slice pass32160)) (Retain.merge (rank_slice pass32192) (rank_slice pass32224)))
theorem part0252 : Retain bank27 fit27 27 32256 128 := (Retain.merge (Retain.merge (rank_slice pass32256) (rank_slice pass32288)) (Retain.merge (rank_slice pass32320) (rank_slice pass32352)))
theorem part0253 : Retain bank27 fit27 27 32384 128 := (Retain.merge (Retain.merge (rank_slice pass32384) (Retain.merge (rank_slice pass32416) (checked pass32429))) (Retain.merge (Retain.merge (rank_slice pass32430) (checked pass32450)) (Retain.merge (rank_slice pass32451) (rank_slice pass32483))))
theorem part0254 : Retain bank27 fit27 27 32512 128 := (Retain.merge (Retain.merge (rank_slice pass32512) (rank_slice pass32544)) (Retain.merge (rank_slice pass32576) (rank_slice pass32608)))
theorem part0255 : Retain bank27 fit27 27 32640 128 := (Retain.merge (Retain.merge (rank_slice pass32640) (rank_slice pass32672)) (Retain.merge (rank_slice pass32704) (rank_slice pass32736)))

theorem group015 : Retain bank27 fit27 27 30720 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0240 part0241) (Retain.merge part0242 part0243)) (Retain.merge (Retain.merge part0244 part0245) (Retain.merge part0246 part0247))) (Retain.merge (Retain.merge (Retain.merge part0248 part0249) (Retain.merge part0250 part0251)) (Retain.merge (Retain.merge part0252 part0253) (Retain.merge part0254 part0255))))

end Upper29.Cover.Filter
