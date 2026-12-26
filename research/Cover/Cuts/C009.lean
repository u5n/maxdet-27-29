import Cover.Filters.Q0144
import Cover.Filters.Q0145
import Cover.Filters.Q0146
import Cover.Filters.Q0147
import Cover.Filters.Q0148
import Cover.Filters.Q0149
import Cover.Filters.Q0150
import Cover.Filters.Q0151
import Cover.Filters.Q0152
import Cover.Filters.Q0153
import Cover.Filters.Q0154
import Cover.Filters.Q0155
import Cover.Filters.Q0156
import Cover.Filters.Q0157
import Cover.Filters.Q0158
import Cover.Filters.Q0159
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0144 : Retain bank27 fit27 27 18432 128 := (Retain.merge (Retain.merge (rank_slice pass18432) (rank_slice pass18464)) (Retain.merge (rank_slice pass18496) (rank_slice pass18528)))
theorem part0145 : Retain bank27 fit27 27 18560 128 := (Retain.merge (Retain.merge (rank_slice pass18560) (rank_slice pass18592)) (Retain.merge (rank_slice pass18624) (rank_slice pass18656)))
theorem part0146 : Retain bank27 fit27 27 18688 128 := (Retain.merge (Retain.merge (rank_slice pass18688) (rank_slice pass18720)) (Retain.merge (rank_slice pass18752) (rank_slice pass18784)))
theorem part0147 : Retain bank27 fit27 27 18816 128 := (Retain.merge (Retain.merge (rank_slice pass18816) (rank_slice pass18848)) (Retain.merge (rank_slice pass18880) (rank_slice pass18912)))
theorem part0148 : Retain bank27 fit27 27 18944 128 := (Retain.merge (Retain.merge (rank_slice pass18944) (rank_slice pass18976)) (Retain.merge (rank_slice pass19008) (rank_slice pass19040)))
theorem part0149 : Retain bank27 fit27 27 19072 128 := (Retain.merge (Retain.merge (rank_slice pass19072) (rank_slice pass19104)) (Retain.merge (rank_slice pass19136) (rank_slice pass19168)))
theorem part0150 : Retain bank27 fit27 27 19200 128 := (Retain.merge (Retain.merge (rank_slice pass19200) (rank_slice pass19232)) (Retain.merge (rank_slice pass19264) (rank_slice pass19296)))
theorem part0151 : Retain bank27 fit27 27 19328 128 := (Retain.merge (Retain.merge (rank_slice pass19328) (rank_slice pass19360)) (Retain.merge (rank_slice pass19392) (rank_slice pass19424)))
theorem part0152 : Retain bank27 fit27 27 19456 128 := (Retain.merge (Retain.merge (rank_slice pass19456) (rank_slice pass19488)) (Retain.merge (rank_slice pass19520) (rank_slice pass19552)))
theorem part0153 : Retain bank27 fit27 27 19584 128 := (Retain.merge (Retain.merge (rank_slice pass19584) (rank_slice pass19616)) (Retain.merge (rank_slice pass19648) (rank_slice pass19680)))
theorem part0154 : Retain bank27 fit27 27 19712 128 := (Retain.merge (Retain.merge (rank_slice pass19712) (rank_slice pass19744)) (Retain.merge (rank_slice pass19776) (rank_slice pass19808)))
theorem part0155 : Retain bank27 fit27 27 19840 128 := (Retain.merge (Retain.merge (rank_slice pass19840) (rank_slice pass19872)) (Retain.merge (rank_slice pass19904) (rank_slice pass19936)))
theorem part0156 : Retain bank27 fit27 27 19968 128 := (Retain.merge (Retain.merge (rank_slice pass19968) (rank_slice pass20000)) (Retain.merge (rank_slice pass20032) (rank_slice pass20064)))
theorem part0157 : Retain bank27 fit27 27 20096 128 := (Retain.merge (Retain.merge (rank_slice pass20096) (rank_slice pass20128)) (Retain.merge (rank_slice pass20160) (rank_slice pass20192)))
theorem part0158 : Retain bank27 fit27 27 20224 128 := (Retain.merge (Retain.merge (rank_slice pass20224) (rank_slice pass20256)) (Retain.merge (rank_slice pass20288) (rank_slice pass20320)))
theorem part0159 : Retain bank27 fit27 27 20352 128 := (Retain.merge (Retain.merge (rank_slice pass20352) (rank_slice pass20384)) (Retain.merge (rank_slice pass20416) (rank_slice pass20448)))

theorem group009 : Retain bank27 fit27 27 18432 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0144 part0145) (Retain.merge part0146 part0147)) (Retain.merge (Retain.merge part0148 part0149) (Retain.merge part0150 part0151))) (Retain.merge (Retain.merge (Retain.merge part0152 part0153) (Retain.merge part0154 part0155)) (Retain.merge (Retain.merge part0156 part0157) (Retain.merge part0158 part0159))))

end Upper29.Cover.Filter
