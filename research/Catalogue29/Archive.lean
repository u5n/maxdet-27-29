import Catalogue29.Bulk
import Catalogue29.Sparse
import Catalogue29.Panels
import Archive29.Extra

/-!
# Pair exclusion on the complete supplied strict order-29 archive

The finite catalogue is defined by its Lean input data. Alignment to
the external gzip stream is checked separately by verify_rows.py.
The proof does not take the output of that comparator as a premise.
Coverage of all hypothetical improvements by the supplied catalogue
is a different statement and is isolated as a separate assumption.
-/
namespace Catalogue29
open Exact Exact.Fibre Matrix

def archive : List (Sq 29) :=
  bulk ++ sparse ++ Panels.list ++ Archive29.combined.map Prod.snd

theorem archive_length : archive.length = 1062989 := by
  rw [archive,List.length_append,List.length_append,List.length_append,
    bulk_length,sparse_length,List.length_map,Archive29.combined_length,
    show Panels.list.length = 3 by rfl]

theorem archive_rejected : Rejects archive := by
  intro X s sm mem
  simp only [archive,List.mem_append] at mem
  rcases mem with ((h|h)|h)|h
  · exact bulk_rejected _ s sm h
  · exact sparse_rejected _ s sm h
  · exact Panels.excludes s h
  obtain ⟨⟨i,G⟩,h,e⟩ := List.mem_map.mp h
  exact Archive29.combined_refuted h s e.symm

theorem no_pair {X : Sq 29} (s : Signs X) :
    ¬ (Represents archive (gram X) ∧ Represents archive (gram Xᵀ)) :=
  archive_rejected.pair s

theorem optimal_if_covered (h : Coverage archive) :
    Optimal 29 1188957517256767569920 := archive_rejected.optimal h

end Catalogue29
