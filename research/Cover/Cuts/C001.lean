import Cover.Filters.Q0016
import Cover.Filters.Q0017
import Cover.Filters.Q0018
import Cover.Filters.Q0019
import Cover.Filters.Q0020
import Cover.Filters.Q0021
import Cover.Filters.Q0022
import Cover.Filters.Q0023
import Cover.Filters.Q0024
import Cover.Filters.Q0025
import Cover.Filters.Q0026
import Cover.Filters.Q0027
import Cover.Filters.Q0028
import Cover.Filters.Q0029
import Cover.Filters.Q0030
import Cover.Filters.Q0031
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0016 : Retain bank27 fit27 27 2048 128 := (Retain.merge (Retain.merge (rank_slice pass2048) (rank_slice pass2080)) (Retain.merge (rank_slice pass2112) (rank_slice pass2144)))
theorem part0017 : Retain bank27 fit27 27 2176 128 := (Retain.merge (Retain.merge (rank_slice pass2176) (rank_slice pass2208)) (Retain.merge (rank_slice pass2240) (rank_slice pass2272)))
theorem part0018 : Retain bank27 fit27 27 2304 128 := (Retain.merge (Retain.merge (rank_slice pass2304) (rank_slice pass2336)) (Retain.merge (rank_slice pass2368) (rank_slice pass2400)))
theorem part0019 : Retain bank27 fit27 27 2432 128 := (Retain.merge (Retain.merge (rank_slice pass2432) (rank_slice pass2464)) (Retain.merge (rank_slice pass2496) (rank_slice pass2528)))
theorem part0020 : Retain bank27 fit27 27 2560 128 := (Retain.merge (Retain.merge (rank_slice pass2560) (rank_slice pass2592)) (Retain.merge (rank_slice pass2624) (rank_slice pass2656)))
theorem part0021 : Retain bank27 fit27 27 2688 128 := (Retain.merge (Retain.merge (rank_slice pass2688) (rank_slice pass2720)) (Retain.merge (rank_slice pass2752) (rank_slice pass2784)))
theorem part0022 : Retain bank27 fit27 27 2816 128 := (Retain.merge (Retain.merge (rank_slice pass2816) (rank_slice pass2848)) (Retain.merge (rank_slice pass2880) (rank_slice pass2912)))
theorem part0023 : Retain bank27 fit27 27 2944 128 := (Retain.merge (Retain.merge (rank_slice pass2944) (rank_slice pass2976)) (Retain.merge (rank_slice pass3008) (rank_slice pass3040)))
theorem part0024 : Retain bank27 fit27 27 3072 128 := (Retain.merge (Retain.merge (rank_slice pass3072) (rank_slice pass3104)) (Retain.merge (rank_slice pass3136) (rank_slice pass3168)))
theorem part0025 : Retain bank27 fit27 27 3200 128 := (Retain.merge (Retain.merge (rank_slice pass3200) (rank_slice pass3232)) (Retain.merge (rank_slice pass3264) (rank_slice pass3296)))
theorem part0026 : Retain bank27 fit27 27 3328 128 := (Retain.merge (Retain.merge (rank_slice pass3328) (rank_slice pass3360)) (Retain.merge (rank_slice pass3392) (rank_slice pass3424)))
theorem part0027 : Retain bank27 fit27 27 3456 128 := (Retain.merge (Retain.merge (rank_slice pass3456) (rank_slice pass3488)) (Retain.merge (rank_slice pass3520) (rank_slice pass3552)))
theorem part0028 : Retain bank27 fit27 27 3584 128 := (Retain.merge (Retain.merge (rank_slice pass3584) (rank_slice pass3616)) (Retain.merge (rank_slice pass3648) (rank_slice pass3680)))
theorem part0029 : Retain bank27 fit27 27 3712 128 := (Retain.merge (Retain.merge (rank_slice pass3712) (rank_slice pass3744)) (Retain.merge (rank_slice pass3776) (rank_slice pass3808)))
theorem part0030 : Retain bank27 fit27 27 3840 128 := (Retain.merge (Retain.merge (rank_slice pass3840) (rank_slice pass3872)) (Retain.merge (rank_slice pass3904) (rank_slice pass3936)))
theorem part0031 : Retain bank27 fit27 27 3968 128 := (Retain.merge (Retain.merge (rank_slice pass3968) (rank_slice pass4000)) (Retain.merge (rank_slice pass4032) (rank_slice pass4064)))

theorem group001 : Retain bank27 fit27 27 2048 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0016 part0017) (Retain.merge part0018 part0019)) (Retain.merge (Retain.merge part0020 part0021) (Retain.merge part0022 part0023))) (Retain.merge (Retain.merge (Retain.merge part0024 part0025) (Retain.merge part0026 part0027)) (Retain.merge (Retain.merge part0028 part0029) (Retain.merge part0030 part0031))))

end Upper29.Cover.Filter
