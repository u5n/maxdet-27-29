import Cover.Deck
import Cover.Sheets.H8063
import Cover.Sheets.H8066
import Cover.Sheets.H8069
import Cover.Sheets.H8072
import Cover.Sheets.H8075
import Cover.Sheets.H8078
import Cover.Sheets.H8081

namespace Upper29.Cover.Ends
open Global29
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

noncomputable def job8064 : Deck 8064 8065 := Deck.noWord s8064_ok rfl
noncomputable def job8065 : Deck 8065 8066 := Deck.noWord s8065_ok rfl
noncomputable def job8066 : Deck 8066 8067 := Deck.noWord s8066_ok rfl
noncomputable def job8067 : Deck 8067 8068 := Deck.noWord s8067_ok rfl
noncomputable def job8068 : Deck 8068 8069 := Deck.noWord s8068_ok rfl
noncomputable def job8069 : Deck 8069 8070 := Deck.noWord s8069_ok rfl
noncomputable def job8070 : Deck 8070 8071 := Deck.entry s8070_ok 1 rfl
noncomputable def job8071 : Deck 8071 8072 := Deck.noWord s8071_ok rfl
noncomputable def job8072 : Deck 8072 8073 := Deck.noWord s8072_ok rfl
noncomputable def job8073 : Deck 8073 8074 := Deck.noWord s8073_ok rfl
noncomputable def job8074 : Deck 8074 8075 := Deck.noWord s8074_ok rfl
noncomputable def job8075 : Deck 8075 8076 := Deck.noWord s8075_ok rfl
noncomputable def job8076 : Deck 8076 8077 := Deck.noWord s8076_ok rfl
noncomputable def job8077 : Deck 8077 8078 := Deck.noWord s8077_ok rfl
noncomputable def job8078 : Deck 8078 8079 := Deck.noWord s8078_ok rfl
noncomputable def job8079 : Deck 8079 8080 := Deck.noWord s8079_ok rfl
noncomputable def job8080 : Deck 8080 8081 := Deck.noWord s8080_ok rfl
noncomputable def job8081 : Deck 8081 8082 := Deck.noWord s8081_ok rfl
noncomputable def job8082 : Deck 8082 8083 := Deck.noWord s8082_ok rfl
noncomputable def job8083 : Deck 8083 8084 := Deck.noWord s8083_ok rfl

noncomputable def deck084 : Deck 8064 8084 :=
  (Deck.merge (Deck.merge (Deck.merge (Deck.merge job8064 job8065) (Deck.merge job8066 (Deck.merge job8067 job8068))) (Deck.merge (Deck.merge job8069 job8070) (Deck.merge job8071 (Deck.merge job8072 job8073)))) (Deck.merge (Deck.merge (Deck.merge job8074 job8075) (Deck.merge job8076 (Deck.merge job8077 job8078))) (Deck.merge (Deck.merge job8079 job8080) (Deck.merge job8081 (Deck.merge job8082 job8083)))))

end Upper29.Cover.Ends
