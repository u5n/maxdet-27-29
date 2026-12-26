import Cover.Decks.D000
import Cover.Decks.D001
import Cover.Decks.D002
import Cover.Decks.G000
import Cover.Decks.G001
import Cover.Decks.G002
import Cover.Decks.D009
import Cover.Decks.D011
import Cover.Decks.G003
import Cover.Decks.D015
import Cover.Decks.D016
import Cover.Decks.D017
import Cover.Decks.G004
import Cover.Decks.G005
import Cover.Decks.G006
import Cover.Decks.G007
import Cover.Decks.G008
import Cover.Decks.G009
import Cover.Decks.G010
import Cover.Decks.G011
import Cover.Decks.G012
import Cover.Decks.G013
import Cover.Decks.G014
import Cover.Decks.G015
import Cover.Decks.G016
import Cover.Decks.G017
import Cover.Decks.G018
import Cover.Decks.G019
import Cover.Decks.G020
import Cover.Decks.D081
import Cover.Decks.D082
import Cover.Decks.D083
import Cover.Decks.D084

namespace Upper29.Cover.Ends
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

noncomputable def deck : Deck 0 fit27.size :=
  (Deck.merge (Deck.merge (Deck.merge (Deck.merge (Deck.merge (Deck.merge deck000 deck001) (Deck.merge deck002 (Deck.merge deck003 deck004))) (Deck.merge (Deck.merge deck005 deck006) (Deck.merge deck007 (Deck.merge deck008 deck009)))) (Deck.merge (Deck.merge (Deck.merge deck010 deck011) (Deck.merge deck012 (Deck.merge deck013 deck014))) (Deck.merge (Deck.merge deck015 (Deck.merge deck016 deck017)) (Deck.merge deck018 (Deck.merge deck019 deck020))))) (Deck.merge (Deck.merge (Deck.merge (Deck.merge deck021 deck022) (Deck.merge deck023 (Deck.merge deck024 deck025))) (Deck.merge (Deck.merge deck026 deck027) (Deck.merge deck028 (Deck.merge deck029 deck030)))) (Deck.merge (Deck.merge (Deck.merge deck031 deck032) (Deck.merge deck033 (Deck.merge deck034 deck035))) (Deck.merge (Deck.merge deck036 (Deck.merge deck037 deck038)) (Deck.merge deck039 (Deck.merge deck040 deck041)))))) (Deck.merge (Deck.merge (Deck.merge (Deck.merge (Deck.merge deck042 deck043) (Deck.merge deck044 (Deck.merge deck045 deck046))) (Deck.merge (Deck.merge deck047 deck048) (Deck.merge deck049 (Deck.merge deck050 deck051)))) (Deck.merge (Deck.merge (Deck.merge deck052 deck053) (Deck.merge deck054 (Deck.merge deck055 deck056))) (Deck.merge (Deck.merge deck057 (Deck.merge deck058 deck059)) (Deck.merge deck060 (Deck.merge deck061 deck062))))) (Deck.merge (Deck.merge (Deck.merge (Deck.merge deck063 deck064) (Deck.merge deck065 (Deck.merge deck066 deck067))) (Deck.merge (Deck.merge deck068 (Deck.merge deck069 deck070)) (Deck.merge deck071 (Deck.merge deck072 deck073)))) (Deck.merge (Deck.merge (Deck.merge deck074 deck075) (Deck.merge deck076 (Deck.merge deck077 deck078))) (Deck.merge (Deck.merge deck079 (Deck.merge deck080 deck081)) (Deck.merge deck082 (Deck.merge deck083 deck084)))))))

private theorem counted {l h : ℕ} (d : Deck l h) (n : ℕ) (e : d.count=n) :
    d.rows.length = n := d.length.trans e

private theorem weighed {l h : ℕ} (d : Deck l h) (n : ℕ) (e : d.words=n) :
    Weight d.rows = n := d.size.trans e

theorem deck_length : deck.rows.length = 5849 := counted deck 5849 rfl

theorem deck_weight : Weight deck.rows = 902366 := weighed deck 902366 rfl

end Upper29.Cover.Ends
