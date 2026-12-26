import Cover.Filters.Q0160
import Cover.Filters.Q0161
import Cover.Filters.Q0162
import Cover.Filters.Q0163
import Cover.Filters.Q0164
import Cover.Filters.Q0165
import Cover.Filters.Q0166
import Cover.Filters.Q0167
import Cover.Filters.Q0168
import Cover.Filters.Q0169
import Cover.Filters.Q0170
import Cover.Filters.Q0171
import Cover.Filters.Q0172
import Cover.Filters.Q0173
import Cover.Filters.Q0174
import Cover.Filters.Q0175
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0160 : Retain bank27 fit27 27 20480 128 := (Retain.merge (Retain.merge (rank_slice pass20480) (rank_slice pass20512)) (Retain.merge (rank_slice pass20544) (rank_slice pass20576)))
theorem part0161 : Retain bank27 fit27 27 20608 128 := (Retain.merge (Retain.merge (rank_slice pass20608) (rank_slice pass20640)) (Retain.merge (rank_slice pass20672) (rank_slice pass20704)))
theorem part0162 : Retain bank27 fit27 27 20736 128 := (Retain.merge (Retain.merge (rank_slice pass20736) (rank_slice pass20768)) (Retain.merge (rank_slice pass20800) (rank_slice pass20832)))
theorem part0163 : Retain bank27 fit27 27 20864 128 := (Retain.merge (Retain.merge (rank_slice pass20864) (rank_slice pass20896)) (Retain.merge (rank_slice pass20928) (rank_slice pass20960)))
theorem part0164 : Retain bank27 fit27 27 20992 128 := (Retain.merge (Retain.merge (rank_slice pass20992) (rank_slice pass21024)) (Retain.merge (rank_slice pass21056) (rank_slice pass21088)))
theorem part0165 : Retain bank27 fit27 27 21120 128 := (Retain.merge (Retain.merge (rank_slice pass21120) (rank_slice pass21152)) (Retain.merge (rank_slice pass21184) (rank_slice pass21216)))
theorem part0166 : Retain bank27 fit27 27 21248 128 := (Retain.merge (Retain.merge (rank_slice pass21248) (rank_slice pass21280)) (Retain.merge (rank_slice pass21312) (rank_slice pass21344)))
theorem part0167 : Retain bank27 fit27 27 21376 128 := (Retain.merge (Retain.merge (rank_slice pass21376) (rank_slice pass21408)) (Retain.merge (rank_slice pass21440) (rank_slice pass21472)))
theorem part0168 : Retain bank27 fit27 27 21504 128 := (Retain.merge (Retain.merge (rank_slice pass21504) (rank_slice pass21536)) (Retain.merge (rank_slice pass21568) (rank_slice pass21600)))
theorem part0169 : Retain bank27 fit27 27 21632 128 := (Retain.merge (Retain.merge (rank_slice pass21632) (rank_slice pass21664)) (Retain.merge (rank_slice pass21696) (rank_slice pass21728)))
theorem part0170 : Retain bank27 fit27 27 21760 128 := (Retain.merge (Retain.merge (rank_slice pass21760) (rank_slice pass21792)) (Retain.merge (rank_slice pass21824) (rank_slice pass21856)))
theorem part0171 : Retain bank27 fit27 27 21888 128 := (Retain.merge (Retain.merge (rank_slice pass21888) (rank_slice pass21920)) (Retain.merge (rank_slice pass21952) (rank_slice pass21984)))
theorem part0172 : Retain bank27 fit27 27 22016 128 := (Retain.merge (Retain.merge (rank_slice pass22016) (rank_slice pass22048)) (Retain.merge (rank_slice pass22080) (rank_slice pass22112)))
theorem part0173 : Retain bank27 fit27 27 22144 128 := (Retain.merge (Retain.merge (rank_slice pass22144) (rank_slice pass22176)) (Retain.merge (rank_slice pass22208) (rank_slice pass22240)))
theorem part0174 : Retain bank27 fit27 27 22272 128 := (Retain.merge (Retain.merge (rank_slice pass22272) (rank_slice pass22304)) (Retain.merge (rank_slice pass22336) (rank_slice pass22368)))
theorem part0175 : Retain bank27 fit27 27 22400 128 := (Retain.merge (Retain.merge (rank_slice pass22400) (rank_slice pass22432)) (Retain.merge (rank_slice pass22464) (rank_slice pass22496)))

theorem group010 : Retain bank27 fit27 27 20480 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0160 part0161) (Retain.merge part0162 part0163)) (Retain.merge (Retain.merge part0164 part0165) (Retain.merge part0166 part0167))) (Retain.merge (Retain.merge (Retain.merge part0168 part0169) (Retain.merge part0170 part0171)) (Retain.merge (Retain.merge part0172 part0173) (Retain.merge part0174 part0175))))

end Upper29.Cover.Filter
