import Cover.OddKernel

namespace Upper29.Cover.OddLift

structure Bundle where
  rows : List Trial
  n : Nat
  ok : rows.all Trial.test = true
  size : rows.length = n

def Bundle.pair (p q : Bundle) : Bundle :=
  ⟨p.rows ++ q.rows,p.n + q.n, by rw [List.all_append,p.ok,q.ok];rfl,
    by rw [List.length_append,p.size,q.size]⟩

end Upper29.Cover.OddLift
