import Slices.Data
import Slices.Bound
import Catalogue29.Smaller

/-!
# The bit-sliced portion of the order-29 catalogue

The list is the direct decoding of all packet positions. Its definition
has no rejection predicate or postprocessing filter.
-/
namespace Catalogue29
open Exact Exact.Fibre Matrix

def members (a : Slices.Slice) : List (Sq 29) := (List.range a.width).map a.G
def bulk : List (Sq 29) := Slices.Data.checked.flatMap (fun a => members a.1)

theorem bulk_length : bulk.length = 1059191 := by
  rw [bulk,List.length_flatMap]
  simpa only [members,List.length_map,List.length_range,Function.comp_def] using Slices.Data.count

theorem bulk_rejected : Rejects bulk := by
  intro X s sm mem
  obtain ⟨⟨a,ok⟩,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  change a.G j = gram X at eq
  have v := Slices.Slice.valid ok
  have z := a.twins j v.small
  rw [eq] at z
  obtain ⟨U,u,b⟩ := sm _ z
  rw [Fin.card_Ici] at b
  exact v.exclude (List.mem_range.mp hj) s eq.symm u b

end Catalogue29
