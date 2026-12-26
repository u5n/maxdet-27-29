import Order27.PairBind00
import Order27.PairBind01
import Order27.PairBind02
import Order27.PairBind03

namespace Order27.PairBound

theorem all_excluded : ∀ k ∈ table, Excluded k := by
  simp only [table,List.forall_mem_cons]
  exact ⟨item00_ok,
    item01_ok,
    item02_ok,
    item03_ok,
    item04_ok,
    item05_ok,
    item06_ok,
    item07_ok,
    item08_ok,
    item09_ok,
    item10_ok,
    item11_ok, by simp⟩

end Order27.PairBound
