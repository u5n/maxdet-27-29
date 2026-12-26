import Cover.Filters.Q0048
import Cover.Filters.Q0049
import Cover.Filters.Q0050
import Cover.Filters.Q0051
import Cover.Filters.Q0052
import Cover.Filters.Q0053
import Cover.Filters.Q0054
import Cover.Filters.Q0055
import Cover.Filters.Q0056
import Cover.Filters.Q0057
import Cover.Filters.Q0058
import Cover.Filters.Q0059
import Cover.Filters.Q0060
import Cover.Filters.Q0061
import Cover.Filters.Q0062
import Cover.Filters.Q0063
import Cover.Filter

namespace Upper29.Cover.Filter
open Global29
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem part0048 : Retain bank27 fit27 27 6144 128 := (Retain.merge (Retain.merge (rank_slice pass6144) (rank_slice pass6176)) (Retain.merge (rank_slice pass6208) (rank_slice pass6240)))
theorem part0049 : Retain bank27 fit27 27 6272 128 := (Retain.merge (Retain.merge (rank_slice pass6272) (rank_slice pass6304)) (Retain.merge (rank_slice pass6336) (rank_slice pass6368)))
theorem part0050 : Retain bank27 fit27 27 6400 128 := (Retain.merge (Retain.merge (rank_slice pass6400) (rank_slice pass6432)) (Retain.merge (rank_slice pass6464) (rank_slice pass6496)))
theorem part0051 : Retain bank27 fit27 27 6528 128 := (Retain.merge (Retain.merge (rank_slice pass6528) (rank_slice pass6560)) (Retain.merge (rank_slice pass6592) (rank_slice pass6624)))
theorem part0052 : Retain bank27 fit27 27 6656 128 := (Retain.merge (Retain.merge (rank_slice pass6656) (rank_slice pass6688)) (Retain.merge (rank_slice pass6720) (rank_slice pass6752)))
theorem part0053 : Retain bank27 fit27 27 6784 128 := (Retain.merge (Retain.merge (rank_slice pass6784) (rank_slice pass6816)) (Retain.merge (rank_slice pass6848) (rank_slice pass6880)))
theorem part0054 : Retain bank27 fit27 27 6912 128 := (Retain.merge (Retain.merge (rank_slice pass6912) (rank_slice pass6944)) (Retain.merge (rank_slice pass6976) (rank_slice pass7008)))
theorem part0055 : Retain bank27 fit27 27 7040 128 := (Retain.merge (Retain.merge (rank_slice pass7040) (rank_slice pass7072)) (Retain.merge (rank_slice pass7104) (rank_slice pass7136)))
theorem part0056 : Retain bank27 fit27 27 7168 128 := (Retain.merge (Retain.merge (rank_slice pass7168) (rank_slice pass7200)) (Retain.merge (rank_slice pass7232) (rank_slice pass7264)))
theorem part0057 : Retain bank27 fit27 27 7296 128 := (Retain.merge (Retain.merge (rank_slice pass7296) (rank_slice pass7328)) (Retain.merge (rank_slice pass7360) (rank_slice pass7392)))
theorem part0058 : Retain bank27 fit27 27 7424 128 := (Retain.merge (Retain.merge (rank_slice pass7424) (rank_slice pass7456)) (Retain.merge (rank_slice pass7488) (rank_slice pass7520)))
theorem part0059 : Retain bank27 fit27 27 7552 128 := (Retain.merge (Retain.merge (rank_slice pass7552) (rank_slice pass7584)) (Retain.merge (rank_slice pass7616) (rank_slice pass7648)))
theorem part0060 : Retain bank27 fit27 27 7680 128 := (Retain.merge (Retain.merge (rank_slice pass7680) (rank_slice pass7712)) (Retain.merge (rank_slice pass7744) (rank_slice pass7776)))
theorem part0061 : Retain bank27 fit27 27 7808 128 := (Retain.merge (Retain.merge (rank_slice pass7808) (rank_slice pass7840)) (Retain.merge (rank_slice pass7872) (rank_slice pass7904)))
theorem part0062 : Retain bank27 fit27 27 7936 128 := (Retain.merge (Retain.merge (rank_slice pass7936) (rank_slice pass7968)) (Retain.merge (rank_slice pass8000) (rank_slice pass8032)))
theorem part0063 : Retain bank27 fit27 27 8064 128 := (Retain.merge (Retain.merge (rank_slice pass8064) (rank_slice pass8096)) (Retain.merge (rank_slice pass8128) (rank_slice pass8160)))

theorem group003 : Retain bank27 fit27 27 6144 2048 :=
  (Retain.merge (Retain.merge (Retain.merge (Retain.merge part0048 part0049) (Retain.merge part0050 part0051)) (Retain.merge (Retain.merge part0052 part0053) (Retain.merge part0054 part0055))) (Retain.merge (Retain.merge (Retain.merge part0056 part0057) (Retain.merge part0058 part0059)) (Retain.merge (Retain.merge part0060 part0061) (Retain.merge part0062 part0063))))

end Upper29.Cover.Filter
