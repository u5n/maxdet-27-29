import Cover.Filters.Q0096
import Cover.Filters.Q0097
import Cover.Filters.Q0098
import Cover.Filters.Q0099
import Cover.Filters.Q0100
import Cover.Filters.Q0101
import Cover.Filters.Q0102
import Cover.Filters.Q0103
import Cover.Filters.Q0104
import Cover.Filters.Q0105
import Cover.Filters.Q0106
import Cover.Filters.Q0107
import Cover.Filters.Q0108
import Cover.Filters.Q0109
import Cover.Filters.Q0110
import Cover.Filters.Q0111
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0096 : Retain bank27 fit27 27 12288 128 := (Retain.merge (Retain.merge (rank_slice pass12288) (rank_slice pass12320)) (Retain.merge (rank_slice pass12352) (rank_slice pass12384)))
theorem part0097 : Retain bank27 fit27 27 12416 128 := (Retain.merge (Retain.merge (rank_slice pass12416) (rank_slice pass12448)) (Retain.merge (rank_slice pass12480) (rank_slice pass12512)))
theorem part0098 : Retain bank27 fit27 27 12544 128 := (Retain.merge (Retain.merge (rank_slice pass12544) (rank_slice pass12576)) (Retain.merge (rank_slice pass12608) (rank_slice pass12640)))
theorem part0099 : Retain bank27 fit27 27 12672 128 := (Retain.merge (Retain.merge (rank_slice pass12672) (rank_slice pass12704)) (Retain.merge (rank_slice pass12736) (rank_slice pass12768)))
theorem part0100 : Retain bank27 fit27 27 12800 128 := (Retain.merge (Retain.merge (rank_slice pass12800) (rank_slice pass12832)) (Retain.merge (rank_slice pass12864) (rank_slice pass12896)))
theorem part0101 : Retain bank27 fit27 27 12928 128 := (Retain.merge (Retain.merge (rank_slice pass12928) (rank_slice pass12960)) (Retain.merge (rank_slice pass12992) (rank_slice pass13024)))
theorem part0102 : Retain bank27 fit27 27 13056 128 := (Retain.merge (Retain.merge (rank_slice pass13056) (rank_slice pass13088)) (Retain.merge (rank_slice pass13120) (rank_slice pass13152)))
theorem part0103 : Retain bank27 fit27 27 13184 128 := (Retain.merge (Retain.merge (rank_slice pass13184) (rank_slice pass13216)) (Retain.merge (rank_slice pass13248) (rank_slice pass13280)))
theorem part0104 : Retain bank27 fit27 27 13312 128 := (Retain.merge (Retain.merge (rank_slice pass13312) (rank_slice pass13344)) (Retain.merge (rank_slice pass13376) (rank_slice pass13408)))
theorem part0105 : Retain bank27 fit27 27 13440 128 := (Retain.merge (Retain.merge (rank_slice pass13440) (rank_slice pass13472)) (Retain.merge (rank_slice pass13504) (rank_slice pass13536)))
theorem part0106 : Retain bank27 fit27 27 13568 128 := (Retain.merge (Retain.merge (rank_slice pass13568) (rank_slice pass13600)) (Retain.merge (rank_slice pass13632) (rank_slice pass13664)))
theorem part0107 : Retain bank27 fit27 27 13696 128 := (Retain.merge (Retain.merge (rank_slice pass13696) (rank_slice pass13728)) (Retain.merge (rank_slice pass13760) (rank_slice pass13792)))
theorem part0108 : Retain bank27 fit27 27 13824 128 := (Retain.merge (Retain.merge (rank_slice pass13824) (rank_slice pass13856)) (Retain.merge (rank_slice pass13888) (rank_slice pass13920)))
theorem part0109 : Retain bank27 fit27 27 13952 128 := (Retain.merge (Retain.merge (rank_slice pass13952) (rank_slice pass13984)) (Retain.merge (rank_slice pass14016) (rank_slice pass14048)))
theorem part0110 : Retain bank27 fit27 27 14080 128 := (Retain.merge (Retain.merge (rank_slice pass14080) (rank_slice pass14112)) (Retain.merge (rank_slice pass14144) (rank_slice pass14176)))
theorem part0111 : Retain bank27 fit27 27 14208 128 := (Retain.merge (Retain.merge (rank_slice pass14208) (rank_slice pass14240)) (Retain.merge (rank_slice pass14272) (rank_slice pass14304)))

theorem group006 : Retain bank27 fit27 27 12288 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0096 part0097) (Retain.merge part0098 part0099)) (Retain.merge (Retain.merge part0100 part0101) (Retain.merge part0102 part0103))) (Retain.merge (Retain.merge (Retain.merge part0104 part0105) (Retain.merge part0106 part0107)) (Retain.merge (Retain.merge part0108 part0109) (Retain.merge part0110 part0111))))

end Upper29.Cover.Filter
