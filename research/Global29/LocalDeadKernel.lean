import Global29.LocalKernel

/-! An empty pair of masks excludes the entire parent, with no scan. -/
namespace Global29.Screen

def dead (s : Screen) : Bool :=
  s.filters.any (fun v => (v.evenMask == 0) && (v.oddMask == 0))

end Global29.Screen
