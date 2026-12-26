import Cover.Filters.Q0112
import Cover.Filters.Q0113
import Cover.Filters.Q0114
import Cover.Filters.Q0115
import Cover.Filters.Q0116
import Cover.Filters.Q0117
import Cover.Filters.Q0118
import Cover.Filters.Q0119
import Cover.Filters.Q0120
import Cover.Filters.Q0121
import Cover.Filters.Q0122
import Cover.Filters.Q0123
import Cover.Filters.Q0124
import Cover.Filters.Q0125
import Cover.Filters.Q0126
import Cover.Filters.Q0127
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0112 : Retain bank27 fit27 27 14336 128 := (Retain.merge (Retain.merge (rank_slice pass14336) (rank_slice pass14368)) (Retain.merge (rank_slice pass14400) (rank_slice pass14432)))
theorem part0113 : Retain bank27 fit27 27 14464 128 := (Retain.merge (Retain.merge (rank_slice pass14464) (rank_slice pass14496)) (Retain.merge (rank_slice pass14528) (rank_slice pass14560)))
theorem part0114 : Retain bank27 fit27 27 14592 128 := (Retain.merge (Retain.merge (rank_slice pass14592) (rank_slice pass14624)) (Retain.merge (rank_slice pass14656) (rank_slice pass14688)))
theorem part0115 : Retain bank27 fit27 27 14720 128 := (Retain.merge (Retain.merge (rank_slice pass14720) (rank_slice pass14752)) (Retain.merge (rank_slice pass14784) (rank_slice pass14816)))
theorem part0116 : Retain bank27 fit27 27 14848 128 := (Retain.merge (Retain.merge (rank_slice pass14848) (rank_slice pass14880)) (Retain.merge (rank_slice pass14912) (rank_slice pass14944)))
theorem part0117 : Retain bank27 fit27 27 14976 128 := (Retain.merge (Retain.merge (rank_slice pass14976) (rank_slice pass15008)) (Retain.merge (rank_slice pass15040) (rank_slice pass15072)))
theorem part0118 : Retain bank27 fit27 27 15104 128 := (Retain.merge (Retain.merge (rank_slice pass15104) (rank_slice pass15136)) (Retain.merge (rank_slice pass15168) (rank_slice pass15200)))
theorem part0119 : Retain bank27 fit27 27 15232 128 := (Retain.merge (Retain.merge (rank_slice pass15232) (rank_slice pass15264)) (Retain.merge (rank_slice pass15296) (rank_slice pass15328)))
theorem part0120 : Retain bank27 fit27 27 15360 128 := (Retain.merge (Retain.merge (rank_slice pass15360) (rank_slice pass15392)) (Retain.merge (rank_slice pass15424) (rank_slice pass15456)))
theorem part0121 : Retain bank27 fit27 27 15488 128 := (Retain.merge (Retain.merge (rank_slice pass15488) (rank_slice pass15520)) (Retain.merge (rank_slice pass15552) (rank_slice pass15584)))
theorem part0122 : Retain bank27 fit27 27 15616 128 := (Retain.merge (Retain.merge (rank_slice pass15616) (rank_slice pass15648)) (Retain.merge (rank_slice pass15680) (rank_slice pass15712)))
theorem part0123 : Retain bank27 fit27 27 15744 128 := (Retain.merge (Retain.merge (rank_slice pass15744) (rank_slice pass15776)) (Retain.merge (rank_slice pass15808) (rank_slice pass15840)))
theorem part0124 : Retain bank27 fit27 27 15872 128 := (Retain.merge (Retain.merge (rank_slice pass15872) (rank_slice pass15904)) (Retain.merge (rank_slice pass15936) (rank_slice pass15968)))
theorem part0125 : Retain bank27 fit27 27 16000 128 := (Retain.merge (Retain.merge (rank_slice pass16000) (rank_slice pass16032)) (Retain.merge (rank_slice pass16064) (rank_slice pass16096)))
theorem part0126 : Retain bank27 fit27 27 16128 128 := (Retain.merge (Retain.merge (rank_slice pass16128) (rank_slice pass16160)) (Retain.merge (rank_slice pass16192) (rank_slice pass16224)))
theorem part0127 : Retain bank27 fit27 27 16256 128 := (Retain.merge (Retain.merge (rank_slice pass16256) (rank_slice pass16288)) (Retain.merge (rank_slice pass16320) (rank_slice pass16352)))

theorem group007 : Retain bank27 fit27 27 14336 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0112 part0113) (Retain.merge part0114 part0115)) (Retain.merge (Retain.merge part0116 part0117) (Retain.merge part0118 part0119))) (Retain.merge (Retain.merge (Retain.merge part0120 part0121) (Retain.merge part0122 part0123)) (Retain.merge (Retain.merge part0124 part0125) (Retain.merge part0126 part0127))))

end Upper29.Cover.Filter
