import Cover.Filters.Q0128
import Cover.Filters.Q0129
import Cover.Filters.Q0130
import Cover.Filters.Q0131
import Cover.Filters.Q0132
import Cover.Filters.Q0133
import Cover.Filters.Q0134
import Cover.Filters.Q0135
import Cover.Filters.Q0136
import Cover.Filters.Q0137
import Cover.Filters.Q0138
import Cover.Filters.Q0139
import Cover.Filters.Q0140
import Cover.Filters.Q0141
import Cover.Filters.Q0142
import Cover.Filters.Q0143
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0128 : Retain bank27 fit27 27 16384 128 := (Retain.merge (Retain.merge (rank_slice pass16384) (rank_slice pass16416)) (Retain.merge (rank_slice pass16448) (rank_slice pass16480)))
theorem part0129 : Retain bank27 fit27 27 16512 128 := (Retain.merge (Retain.merge (rank_slice pass16512) (rank_slice pass16544)) (Retain.merge (rank_slice pass16576) (rank_slice pass16608)))
theorem part0130 : Retain bank27 fit27 27 16640 128 := (Retain.merge (Retain.merge (rank_slice pass16640) (rank_slice pass16672)) (Retain.merge (rank_slice pass16704) (rank_slice pass16736)))
theorem part0131 : Retain bank27 fit27 27 16768 128 := (Retain.merge (Retain.merge (rank_slice pass16768) (rank_slice pass16800)) (Retain.merge (rank_slice pass16832) (rank_slice pass16864)))
theorem part0132 : Retain bank27 fit27 27 16896 128 := (Retain.merge (Retain.merge (rank_slice pass16896) (rank_slice pass16928)) (Retain.merge (rank_slice pass16960) (rank_slice pass16992)))
theorem part0133 : Retain bank27 fit27 27 17024 128 := (Retain.merge (Retain.merge (rank_slice pass17024) (rank_slice pass17056)) (Retain.merge (rank_slice pass17088) (rank_slice pass17120)))
theorem part0134 : Retain bank27 fit27 27 17152 128 := (Retain.merge (Retain.merge (rank_slice pass17152) (rank_slice pass17184)) (Retain.merge (rank_slice pass17216) (rank_slice pass17248)))
theorem part0135 : Retain bank27 fit27 27 17280 128 := (Retain.merge (Retain.merge (rank_slice pass17280) (rank_slice pass17312)) (Retain.merge (rank_slice pass17344) (rank_slice pass17376)))
theorem part0136 : Retain bank27 fit27 27 17408 128 := (Retain.merge (Retain.merge (rank_slice pass17408) (rank_slice pass17440)) (Retain.merge (rank_slice pass17472) (rank_slice pass17504)))
theorem part0137 : Retain bank27 fit27 27 17536 128 := (Retain.merge (Retain.merge (rank_slice pass17536) (rank_slice pass17568)) (Retain.merge (rank_slice pass17600) (rank_slice pass17632)))
theorem part0138 : Retain bank27 fit27 27 17664 128 := (Retain.merge (Retain.merge (rank_slice pass17664) (rank_slice pass17696)) (Retain.merge (rank_slice pass17728) (rank_slice pass17760)))
theorem part0139 : Retain bank27 fit27 27 17792 128 := (Retain.merge (Retain.merge (rank_slice pass17792) (rank_slice pass17824)) (Retain.merge (rank_slice pass17856) (rank_slice pass17888)))
theorem part0140 : Retain bank27 fit27 27 17920 128 := (Retain.merge (Retain.merge (rank_slice pass17920) (rank_slice pass17952)) (Retain.merge (rank_slice pass17984) (rank_slice pass18016)))
theorem part0141 : Retain bank27 fit27 27 18048 128 := (Retain.merge (Retain.merge (rank_slice pass18048) (rank_slice pass18080)) (Retain.merge (rank_slice pass18112) (rank_slice pass18144)))
theorem part0142 : Retain bank27 fit27 27 18176 128 := (Retain.merge (Retain.merge (rank_slice pass18176) (rank_slice pass18208)) (Retain.merge (rank_slice pass18240) (rank_slice pass18272)))
theorem part0143 : Retain bank27 fit27 27 18304 128 := (Retain.merge (Retain.merge (rank_slice pass18304) (rank_slice pass18336)) (Retain.merge (rank_slice pass18368) (rank_slice pass18400)))

theorem group008 : Retain bank27 fit27 27 16384 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0128 part0129) (Retain.merge part0130 part0131)) (Retain.merge (Retain.merge part0132 part0133) (Retain.merge part0134 part0135))) (Retain.merge (Retain.merge (Retain.merge part0136 part0137) (Retain.merge part0138 part0139)) (Retain.merge (Retain.merge part0140 part0141) (Retain.merge part0142 part0143))))

end Upper29.Cover.Filter
