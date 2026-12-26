import Upper29.Border
import Upper29.Kernel

namespace Upper29.Raw

def mat (g : Raw) (r : ℕ) : Exact.Sq r :=
  Matrix.of fun i j => g.cell i.val j.val

end Upper29.Raw
