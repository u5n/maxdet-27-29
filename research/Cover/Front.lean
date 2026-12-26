import Cover.Span
import Global29.LocalKernel

namespace Upper29.Cover.Ends

structure Sheet where
  g : Raw
  a : Gate
  screen : Global29.Screen
  page : Page
  peak : Nat
  reg : Register

def Sheet.ok (s : Sheet) (layer : Layer) (i : Nat) : Bool :=
  suitable s.g 27 && (key 27 s.g == layer.get i) &&
    s.page.algebra s.g 27 goal && s.a.check s.g && s.screen.check s.page &&
    span s.a s.reg s.screen.allow s.page s.peak

end Upper29.Cover.Ends
