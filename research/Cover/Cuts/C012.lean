import Cover.Filters.Q0192
import Cover.Filters.Q0193
import Cover.Filters.Q0194
import Cover.Filters.Q0195
import Cover.Filters.Q0196
import Cover.Filters.Q0197
import Cover.Filters.Q0198
import Cover.Filters.Q0199
import Cover.Filters.Q0200
import Cover.Filters.Q0201
import Cover.Filters.Q0202
import Cover.Filters.Q0203
import Cover.Filters.Q0204
import Cover.Filters.Q0205
import Cover.Filters.Q0206
import Cover.Filters.Q0207
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0192 : Retain bank27 fit27 27 24576 128 := (Retain.merge (Retain.merge (rank_slice pass24576) (rank_slice pass24608)) (Retain.merge (rank_slice pass24640) (rank_slice pass24672)))
theorem part0193 : Retain bank27 fit27 27 24704 128 := (Retain.merge (Retain.merge (rank_slice pass24704) (rank_slice pass24736)) (Retain.merge (rank_slice pass24768) (rank_slice pass24800)))
theorem part0194 : Retain bank27 fit27 27 24832 128 := (Retain.merge (Retain.merge (rank_slice pass24832) (rank_slice pass24864)) (Retain.merge (rank_slice pass24896) (rank_slice pass24928)))
theorem part0195 : Retain bank27 fit27 27 24960 128 := (Retain.merge (Retain.merge (rank_slice pass24960) (rank_slice pass24992)) (Retain.merge (rank_slice pass25024) (rank_slice pass25056)))
theorem part0196 : Retain bank27 fit27 27 25088 128 := (Retain.merge (Retain.merge (rank_slice pass25088) (rank_slice pass25120)) (Retain.merge (rank_slice pass25152) (rank_slice pass25184)))
theorem part0197 : Retain bank27 fit27 27 25216 128 := (Retain.merge (Retain.merge (rank_slice pass25216) (rank_slice pass25248)) (Retain.merge (rank_slice pass25280) (rank_slice pass25312)))
theorem part0198 : Retain bank27 fit27 27 25344 128 := (Retain.merge (Retain.merge (rank_slice pass25344) (rank_slice pass25376)) (Retain.merge (rank_slice pass25408) (rank_slice pass25440)))
theorem part0199 : Retain bank27 fit27 27 25472 128 := (Retain.merge (Retain.merge (rank_slice pass25472) (rank_slice pass25504)) (Retain.merge (rank_slice pass25536) (rank_slice pass25568)))
theorem part0200 : Retain bank27 fit27 27 25600 128 := (Retain.merge (Retain.merge (rank_slice pass25600) (rank_slice pass25632)) (Retain.merge (rank_slice pass25664) (rank_slice pass25696)))
theorem part0201 : Retain bank27 fit27 27 25728 128 := (Retain.merge (Retain.merge (rank_slice pass25728) (rank_slice pass25760)) (Retain.merge (rank_slice pass25792) (rank_slice pass25824)))
theorem part0202 : Retain bank27 fit27 27 25856 128 := (Retain.merge (Retain.merge (rank_slice pass25856) (rank_slice pass25888)) (Retain.merge (rank_slice pass25920) (rank_slice pass25952)))
theorem part0203 : Retain bank27 fit27 27 25984 128 := (Retain.merge (Retain.merge (rank_slice pass25984) (rank_slice pass26016)) (Retain.merge (rank_slice pass26048) (rank_slice pass26080)))
theorem part0204 : Retain bank27 fit27 27 26112 128 := (Retain.merge (Retain.merge (rank_slice pass26112) (rank_slice pass26144)) (Retain.merge (rank_slice pass26176) (rank_slice pass26208)))
theorem part0205 : Retain bank27 fit27 27 26240 128 := (Retain.merge (Retain.merge (rank_slice pass26240) (rank_slice pass26272)) (Retain.merge (rank_slice pass26304) (rank_slice pass26336)))
theorem part0206 : Retain bank27 fit27 27 26368 128 := (Retain.merge (Retain.merge (rank_slice pass26368) (rank_slice pass26400)) (Retain.merge (rank_slice pass26432) (rank_slice pass26464)))
theorem part0207 : Retain bank27 fit27 27 26496 128 := (Retain.merge (Retain.merge (rank_slice pass26496) (rank_slice pass26528)) (Retain.merge (rank_slice pass26560) (rank_slice pass26592)))

theorem group012 : Retain bank27 fit27 27 24576 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0192 part0193) (Retain.merge part0194 part0195)) (Retain.merge (Retain.merge part0196 part0197) (Retain.merge part0198 part0199))) (Retain.merge (Retain.merge (Retain.merge part0200 part0201) (Retain.merge part0202 part0203)) (Retain.merge (Retain.merge part0204 part0205) (Retain.merge part0206 part0207))))

end Upper29.Cover.Filter
