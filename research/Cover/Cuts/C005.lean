import Cover.Filters.Q0080
import Cover.Filters.Q0081
import Cover.Filters.Q0082
import Cover.Filters.Q0083
import Cover.Filters.Q0084
import Cover.Filters.Q0085
import Cover.Filters.Q0086
import Cover.Filters.Q0087
import Cover.Filters.Q0088
import Cover.Filters.Q0089
import Cover.Filters.Q0090
import Cover.Filters.Q0091
import Cover.Filters.Q0092
import Cover.Filters.Q0093
import Cover.Filters.Q0094
import Cover.Filters.Q0095
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0080 : Retain bank27 fit27 27 10240 128 := (Retain.merge (Retain.merge (rank_slice pass10240) (rank_slice pass10272)) (Retain.merge (rank_slice pass10304) (rank_slice pass10336)))
theorem part0081 : Retain bank27 fit27 27 10368 128 := (Retain.merge (Retain.merge (rank_slice pass10368) (rank_slice pass10400)) (Retain.merge (rank_slice pass10432) (rank_slice pass10464)))
theorem part0082 : Retain bank27 fit27 27 10496 128 := (Retain.merge (Retain.merge (rank_slice pass10496) (rank_slice pass10528)) (Retain.merge (rank_slice pass10560) (rank_slice pass10592)))
theorem part0083 : Retain bank27 fit27 27 10624 128 := (Retain.merge (Retain.merge (rank_slice pass10624) (rank_slice pass10656)) (Retain.merge (rank_slice pass10688) (rank_slice pass10720)))
theorem part0084 : Retain bank27 fit27 27 10752 128 := (Retain.merge (Retain.merge (rank_slice pass10752) (rank_slice pass10784)) (Retain.merge (rank_slice pass10816) (rank_slice pass10848)))
theorem part0085 : Retain bank27 fit27 27 10880 128 := (Retain.merge (Retain.merge (rank_slice pass10880) (rank_slice pass10912)) (Retain.merge (rank_slice pass10944) (rank_slice pass10976)))
theorem part0086 : Retain bank27 fit27 27 11008 128 := (Retain.merge (Retain.merge (rank_slice pass11008) (rank_slice pass11040)) (Retain.merge (rank_slice pass11072) (rank_slice pass11104)))
theorem part0087 : Retain bank27 fit27 27 11136 128 := (Retain.merge (Retain.merge (rank_slice pass11136) (rank_slice pass11168)) (Retain.merge (rank_slice pass11200) (rank_slice pass11232)))
theorem part0088 : Retain bank27 fit27 27 11264 128 := (Retain.merge (Retain.merge (rank_slice pass11264) (rank_slice pass11296)) (Retain.merge (rank_slice pass11328) (rank_slice pass11360)))
theorem part0089 : Retain bank27 fit27 27 11392 128 := (Retain.merge (Retain.merge (rank_slice pass11392) (rank_slice pass11424)) (Retain.merge (rank_slice pass11456) (rank_slice pass11488)))
theorem part0090 : Retain bank27 fit27 27 11520 128 := (Retain.merge (Retain.merge (rank_slice pass11520) (rank_slice pass11552)) (Retain.merge (rank_slice pass11584) (rank_slice pass11616)))
theorem part0091 : Retain bank27 fit27 27 11648 128 := (Retain.merge (Retain.merge (rank_slice pass11648) (rank_slice pass11680)) (Retain.merge (rank_slice pass11712) (rank_slice pass11744)))
theorem part0092 : Retain bank27 fit27 27 11776 128 := (Retain.merge (Retain.merge (rank_slice pass11776) (rank_slice pass11808)) (Retain.merge (rank_slice pass11840) (rank_slice pass11872)))
theorem part0093 : Retain bank27 fit27 27 11904 128 := (Retain.merge (Retain.merge (rank_slice pass11904) (rank_slice pass11936)) (Retain.merge (rank_slice pass11968) (rank_slice pass12000)))
theorem part0094 : Retain bank27 fit27 27 12032 128 := (Retain.merge (Retain.merge (rank_slice pass12032) (rank_slice pass12064)) (Retain.merge (rank_slice pass12096) (rank_slice pass12128)))
theorem part0095 : Retain bank27 fit27 27 12160 128 := (Retain.merge (Retain.merge (rank_slice pass12160) (rank_slice pass12192)) (Retain.merge (rank_slice pass12224) (rank_slice pass12256)))

theorem group005 : Retain bank27 fit27 27 10240 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0080 part0081) (Retain.merge part0082 part0083)) (Retain.merge (Retain.merge part0084 part0085) (Retain.merge part0086 part0087))) (Retain.merge (Retain.merge (Retain.merge part0088 part0089) (Retain.merge part0090 part0091)) (Retain.merge (Retain.merge part0092 part0093) (Retain.merge part0094 part0095))))

end Upper29.Cover.Filter
