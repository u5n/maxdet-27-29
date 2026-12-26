import Cover.Prune
import Global29.Short

/-! Every one of the registered short-vector hints uses this implication. -/
namespace Upper29.Cover.Ends.Fast

theorem proved : ShortRule := by
  intro X g R w b j pot new place cap row t
  exact Global29.Short.alive pot.signs pot.cand new place cap row t

end Upper29.Cover.Ends.Fast
