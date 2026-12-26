import Cover.Filters.Q0032
import Cover.Filters.Q0033
import Cover.Filters.Q0034
import Cover.Filters.Q0035
import Cover.Filters.Q0036
import Cover.Filters.Q0037
import Cover.Filters.Q0038
import Cover.Filters.Q0039
import Cover.Filters.Q0040
import Cover.Filters.Q0041
import Cover.Filters.Q0042
import Cover.Filters.Q0043
import Cover.Filters.Q0044
import Cover.Filters.Q0045
import Cover.Filters.Q0046
import Cover.Filters.Q0047
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0032 : Retain bank27 fit27 27 4096 128 := (Retain.merge (Retain.merge (rank_slice pass4096) (rank_slice pass4128)) (Retain.merge (rank_slice pass4160) (rank_slice pass4192)))
theorem part0033 : Retain bank27 fit27 27 4224 128 := (Retain.merge (Retain.merge (rank_slice pass4224) (rank_slice pass4256)) (Retain.merge (rank_slice pass4288) (rank_slice pass4320)))
theorem part0034 : Retain bank27 fit27 27 4352 128 := (Retain.merge (Retain.merge (rank_slice pass4352) (rank_slice pass4384)) (Retain.merge (rank_slice pass4416) (rank_slice pass4448)))
theorem part0035 : Retain bank27 fit27 27 4480 128 := (Retain.merge (Retain.merge (rank_slice pass4480) (rank_slice pass4512)) (Retain.merge (rank_slice pass4544) (rank_slice pass4576)))
theorem part0036 : Retain bank27 fit27 27 4608 128 := (Retain.merge (Retain.merge (rank_slice pass4608) (rank_slice pass4640)) (Retain.merge (rank_slice pass4672) (rank_slice pass4704)))
theorem part0037 : Retain bank27 fit27 27 4736 128 := (Retain.merge (Retain.merge (rank_slice pass4736) (rank_slice pass4768)) (Retain.merge (rank_slice pass4800) (rank_slice pass4832)))
theorem part0038 : Retain bank27 fit27 27 4864 128 := (Retain.merge (Retain.merge (rank_slice pass4864) (rank_slice pass4896)) (Retain.merge (rank_slice pass4928) (rank_slice pass4960)))
theorem part0039 : Retain bank27 fit27 27 4992 128 := (Retain.merge (Retain.merge (rank_slice pass4992) (rank_slice pass5024)) (Retain.merge (rank_slice pass5056) (rank_slice pass5088)))
theorem part0040 : Retain bank27 fit27 27 5120 128 := (Retain.merge (Retain.merge (rank_slice pass5120) (rank_slice pass5152)) (Retain.merge (rank_slice pass5184) (rank_slice pass5216)))
theorem part0041 : Retain bank27 fit27 27 5248 128 := (Retain.merge (Retain.merge (rank_slice pass5248) (rank_slice pass5280)) (Retain.merge (rank_slice pass5312) (rank_slice pass5344)))
theorem part0042 : Retain bank27 fit27 27 5376 128 := (Retain.merge (Retain.merge (rank_slice pass5376) (rank_slice pass5408)) (Retain.merge (rank_slice pass5440) (rank_slice pass5472)))
theorem part0043 : Retain bank27 fit27 27 5504 128 := (Retain.merge (Retain.merge (rank_slice pass5504) (rank_slice pass5536)) (Retain.merge (rank_slice pass5568) (rank_slice pass5600)))
theorem part0044 : Retain bank27 fit27 27 5632 128 := (Retain.merge (Retain.merge (rank_slice pass5632) (rank_slice pass5664)) (Retain.merge (rank_slice pass5696) (rank_slice pass5728)))
theorem part0045 : Retain bank27 fit27 27 5760 128 := (Retain.merge (Retain.merge (rank_slice pass5760) (rank_slice pass5792)) (Retain.merge (rank_slice pass5824) (rank_slice pass5856)))
theorem part0046 : Retain bank27 fit27 27 5888 128 := (Retain.merge (Retain.merge (rank_slice pass5888) (rank_slice pass5920)) (Retain.merge (rank_slice pass5952) (rank_slice pass5984)))
theorem part0047 : Retain bank27 fit27 27 6016 128 := (Retain.merge (Retain.merge (rank_slice pass6016) (rank_slice pass6048)) (Retain.merge (rank_slice pass6080) (rank_slice pass6112)))

theorem group002 : Retain bank27 fit27 27 4096 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0032 part0033) (Retain.merge part0034 part0035)) (Retain.merge (Retain.merge part0036 part0037) (Retain.merge part0038 part0039))) (Retain.merge (Retain.merge (Retain.merge part0040 part0041) (Retain.merge part0042 part0043)) (Retain.merge (Retain.merge part0044 part0045) (Retain.merge part0046 part0047))))

end Upper29.Cover.Filter
