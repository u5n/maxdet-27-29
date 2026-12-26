import Cover.Flows.F000
import Cover.Flows.F001
import Cover.Flows.F002
import Cover.Flows.F003
import Cover.Flows.F004
import Cover.Flows.F005
import Cover.Flows.F006
import Cover.Flows.F007_021

namespace Upper29.Cover.Sprint
open Global29

theorem flows : Flows fit26 bank27 0 fit26.size :=
  (Flows.merge (Flows.merge (Flows.merge (Flows.merge flow_000 flow_001) (Flows.merge flow_002 (Flows.merge flow_003 flow_004))) (Flows.merge (Flows.merge flow_005 (Flows.merge flow_006 flow_007)) (Flows.merge flow_008 (Flows.merge flow_009 flow_010)))) (Flows.merge (Flows.merge (Flows.merge flow_011 flow_012) (Flows.merge flow_013 (Flows.merge flow_014 flow_015))) (Flows.merge (Flows.merge flow_016 (Flows.merge flow_017 flow_018)) (Flows.merge flow_019 (Flows.merge flow_020 flow_021)))))

end Upper29.Cover.Sprint
