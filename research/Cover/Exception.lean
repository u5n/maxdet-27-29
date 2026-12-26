import Cover.Chain

/-! An obstruction to 27 sign rows alone closes the corresponding task. -/
namespace Upper29.Cover.Ends
open Exact Matrix

theorem no_rows {s : Sheet} {k : ℕ} (code : key 27 s.g = fit27.get k)
    (impossible : ∀ {X : Sq 29} {R : Set29} {w : Fin 27 → I} {d : ℕ},
      Signs X → Candidate (gram X) d → Presented (gram X) R (fit27.get k) w → False) :
    Closed (k,s) := by
  rintro X p ⟨_,R,i,j,_,win⟩
  obtain ⟨ch⟩ := win.2.2.2.2.2.2.2
  have placed := presented ch.place p.cand
  change Presented (gram X) R (key 27 s.g) ch.w at placed
  rw [code] at placed
  exact impossible p.signs p.cand placed

end Upper29.Cover.Ends
