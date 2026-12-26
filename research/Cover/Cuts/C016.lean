import Cover.Filters.Q0256
import Cover.Filters.Q0257
import Cover.Filters.Q0258
import Cover.Filters.Q0259
import Cover.Filters.Q0260
import Cover.Filters.Q0261
import Cover.Filters.Q0262
import Cover.Filters.Q0263
import Cover.Filters.Q0264
import Cover.Filters.Q0265
import Cover.Filters.Q0266
import Cover.Filters.Q0267
import Cover.Filters.Q0268
import Cover.Filters.Q0269
import Cover.Filters.Q0270
import Cover.Filters.Q0271
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0256 : Retain bank27 fit27 27 32768 128 := (Retain.merge (Retain.merge (rank_slice pass32768) (rank_slice pass32800)) (Retain.merge (rank_slice pass32832) (rank_slice pass32864)))
theorem part0257 : Retain bank27 fit27 27 32896 128 := (Retain.merge (Retain.merge (rank_slice pass32896) (rank_slice pass32928)) (Retain.merge (rank_slice pass32960) (rank_slice pass32992)))
theorem part0258 : Retain bank27 fit27 27 33024 128 := (Retain.merge (Retain.merge (rank_slice pass33024) (rank_slice pass33056)) (Retain.merge (rank_slice pass33088) (rank_slice pass33120)))
theorem part0259 : Retain bank27 fit27 27 33152 128 := (Retain.merge (Retain.merge (rank_slice pass33152) (rank_slice pass33184)) (Retain.merge (rank_slice pass33216) (rank_slice pass33248)))
theorem part0260 : Retain bank27 fit27 27 33280 128 := (Retain.merge (Retain.merge (rank_slice pass33280) (rank_slice pass33312)) (Retain.merge (rank_slice pass33344) (rank_slice pass33376)))
theorem part0261 : Retain bank27 fit27 27 33408 128 := (Retain.merge (Retain.merge (rank_slice pass33408) (rank_slice pass33440)) (Retain.merge (rank_slice pass33472) (rank_slice pass33504)))
theorem part0262 : Retain bank27 fit27 27 33536 128 := (Retain.merge (Retain.merge (rank_slice pass33536) (rank_slice pass33568)) (Retain.merge (rank_slice pass33600) (rank_slice pass33632)))
theorem part0263 : Retain bank27 fit27 27 33664 128 := (Retain.merge (Retain.merge (rank_slice pass33664) (rank_slice pass33696)) (Retain.merge (rank_slice pass33728) (rank_slice pass33760)))
theorem part0264 : Retain bank27 fit27 27 33792 128 := (Retain.merge (Retain.merge (rank_slice pass33792) (rank_slice pass33824)) (Retain.merge (rank_slice pass33856) (rank_slice pass33888)))
theorem part0265 : Retain bank27 fit27 27 33920 128 := (Retain.merge (Retain.merge (rank_slice pass33920) (rank_slice pass33952)) (Retain.merge (rank_slice pass33984) (rank_slice pass34016)))
theorem part0266 : Retain bank27 fit27 27 34048 128 := (Retain.merge (Retain.merge (rank_slice pass34048) (rank_slice pass34080)) (Retain.merge (rank_slice pass34112) (rank_slice pass34144)))
theorem part0267 : Retain bank27 fit27 27 34176 128 := (Retain.merge (Retain.merge (rank_slice pass34176) (rank_slice pass34208)) (Retain.merge (rank_slice pass34240) (rank_slice pass34272)))
theorem part0268 : Retain bank27 fit27 27 34304 128 := (Retain.merge (Retain.merge (rank_slice pass34304) (rank_slice pass34336)) (Retain.merge (rank_slice pass34368) (rank_slice pass34400)))
theorem part0269 : Retain bank27 fit27 27 34432 128 := (Retain.merge (Retain.merge (rank_slice pass34432) (rank_slice pass34464)) (Retain.merge (rank_slice pass34496) (rank_slice pass34528)))
theorem part0270 : Retain bank27 fit27 27 34560 128 := (Retain.merge (Retain.merge (rank_slice pass34560) (rank_slice pass34592)) (Retain.merge (rank_slice pass34624) (rank_slice pass34656)))
theorem part0271 : Retain bank27 fit27 27 34688 128 := (Retain.merge (Retain.merge (rank_slice pass34688) (rank_slice pass34720)) (Retain.merge (rank_slice pass34752) (rank_slice pass34784)))

theorem group016 : Retain bank27 fit27 27 32768 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0256 part0257) (Retain.merge part0258 part0259)) (Retain.merge (Retain.merge part0260 part0261) (Retain.merge part0262 part0263))) (Retain.merge (Retain.merge (Retain.merge part0264 part0265) (Retain.merge part0266 part0267)) (Retain.merge (Retain.merge part0268 part0269) (Retain.merge part0270 part0271))))

end Upper29.Cover.Filter
