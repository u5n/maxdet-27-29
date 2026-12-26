import Cover.Filters.Q0064
import Cover.Filters.Q0065
import Cover.Filters.Q0066
import Cover.Filters.Q0067
import Cover.Filters.Q0068
import Cover.Filters.Q0069
import Cover.Filters.Q0070
import Cover.Filters.Q0071
import Cover.Filters.Q0072
import Cover.Filters.Q0073
import Cover.Filters.Q0074
import Cover.Filters.Q0075
import Cover.Filters.Q0076
import Cover.Filters.Q0077
import Cover.Filters.Q0078
import Cover.Filters.Q0079
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0064 : Retain bank27 fit27 27 8192 128 := (Retain.merge (Retain.merge (rank_slice pass8192) (rank_slice pass8224)) (Retain.merge (rank_slice pass8256) (rank_slice pass8288)))
theorem part0065 : Retain bank27 fit27 27 8320 128 := (Retain.merge (Retain.merge (rank_slice pass8320) (rank_slice pass8352)) (Retain.merge (rank_slice pass8384) (rank_slice pass8416)))
theorem part0066 : Retain bank27 fit27 27 8448 128 := (Retain.merge (Retain.merge (rank_slice pass8448) (rank_slice pass8480)) (Retain.merge (rank_slice pass8512) (rank_slice pass8544)))
theorem part0067 : Retain bank27 fit27 27 8576 128 := (Retain.merge (Retain.merge (rank_slice pass8576) (rank_slice pass8608)) (Retain.merge (rank_slice pass8640) (rank_slice pass8672)))
theorem part0068 : Retain bank27 fit27 27 8704 128 := (Retain.merge (Retain.merge (rank_slice pass8704) (rank_slice pass8736)) (Retain.merge (rank_slice pass8768) (rank_slice pass8800)))
theorem part0069 : Retain bank27 fit27 27 8832 128 := (Retain.merge (Retain.merge (rank_slice pass8832) (rank_slice pass8864)) (Retain.merge (rank_slice pass8896) (rank_slice pass8928)))
theorem part0070 : Retain bank27 fit27 27 8960 128 := (Retain.merge (Retain.merge (rank_slice pass8960) (rank_slice pass8992)) (Retain.merge (rank_slice pass9024) (rank_slice pass9056)))
theorem part0071 : Retain bank27 fit27 27 9088 128 := (Retain.merge (Retain.merge (rank_slice pass9088) (rank_slice pass9120)) (Retain.merge (rank_slice pass9152) (rank_slice pass9184)))
theorem part0072 : Retain bank27 fit27 27 9216 128 := (Retain.merge (Retain.merge (rank_slice pass9216) (rank_slice pass9248)) (Retain.merge (rank_slice pass9280) (rank_slice pass9312)))
theorem part0073 : Retain bank27 fit27 27 9344 128 := (Retain.merge (Retain.merge (rank_slice pass9344) (rank_slice pass9376)) (Retain.merge (rank_slice pass9408) (rank_slice pass9440)))
theorem part0074 : Retain bank27 fit27 27 9472 128 := (Retain.merge (Retain.merge (rank_slice pass9472) (rank_slice pass9504)) (Retain.merge (rank_slice pass9536) (rank_slice pass9568)))
theorem part0075 : Retain bank27 fit27 27 9600 128 := (Retain.merge (Retain.merge (rank_slice pass9600) (rank_slice pass9632)) (Retain.merge (rank_slice pass9664) (rank_slice pass9696)))
theorem part0076 : Retain bank27 fit27 27 9728 128 := (Retain.merge (Retain.merge (rank_slice pass9728) (rank_slice pass9760)) (Retain.merge (rank_slice pass9792) (rank_slice pass9824)))
theorem part0077 : Retain bank27 fit27 27 9856 128 := (Retain.merge (Retain.merge (rank_slice pass9856) (rank_slice pass9888)) (Retain.merge (rank_slice pass9920) (rank_slice pass9952)))
theorem part0078 : Retain bank27 fit27 27 9984 128 := (Retain.merge (Retain.merge (rank_slice pass9984) (rank_slice pass10016)) (Retain.merge (rank_slice pass10048) (rank_slice pass10080)))
theorem part0079 : Retain bank27 fit27 27 10112 128 := (Retain.merge (Retain.merge (rank_slice pass10112) (rank_slice pass10144)) (Retain.merge (rank_slice pass10176) (rank_slice pass10208)))

theorem group004 : Retain bank27 fit27 27 8192 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0064 part0065) (Retain.merge part0066 part0067)) (Retain.merge (Retain.merge part0068 part0069) (Retain.merge part0070 part0071))) (Retain.merge (Retain.merge (Retain.merge part0072 part0073) (Retain.merge part0074 part0075)) (Retain.merge (Retain.merge part0076 part0077) (Retain.merge part0078 part0079))))

end Upper29.Cover.Filter
