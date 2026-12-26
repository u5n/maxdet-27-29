import Direct.Data
import Direct.Bound
import Catalogue29.Smaller

/-!
# Order-29 rectangle certificates using sparse row combinations
-/
namespace Catalogue29
open Exact Exact.Fibre Matrix

def sparse : List (Sq 29) := Direct.Data.checked.map (fun a => a.1.G)

theorem sparse_length : sparse.length = 1801 := by
  rw [sparse,List.length_map]
  exact Direct.Data.count

theorem sparse_rejected : Rejects sparse := by
  intro X s sm mem
  obtain ⟨⟨a,ok⟩,_,eq⟩ := List.mem_map.mp mem
  change a.G = gram X at eq
  have v := Direct.Row.valid ok
  obtain ⟨T,t,b⟩ := v.twins
  rw [eq] at t
  obtain ⟨U,u,d⟩ := sm _ t
  exact v.exclude s eq.symm u (b ▸ d)

end Catalogue29
