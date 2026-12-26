import Global27.Duo08

/-!
# Placing the first two exterior indices at a largest eight-set

All 276 list positions are retained.  The counting theorem concerns
the explicit list, with no assertion of feasibility or distinctness.
-/
namespace Global27.Envelope.Layout08
open Exact Matrix Packed
open Upper29.Cover (Maximum)

def templates := layouts Duo08.books

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 60000 in
theorem count : templates.length=276 := by decide +kernel

theorem every {G : Sq 27} {k : ℕ} (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k)
    {s : Set27} (size : s.card=8) (m : Maximum G s) : Roots G s 8 templates :=
  roots Duo08.accepted c (rare c hk) (Duo08.every c hk size m)

theorem verify (jobs : Checked 8 templates) : Exact.Optimal 27 13293406466724593664 :=
  from_roots (by decide) Panel08.keep Duo08.accepted jobs

theorem classify {X : Sq 27} (jobs : Checked 8 templates)
    (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs=13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X=Archive27.winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ=Archive27.winner.submatrix e e) := by
  apply Panel08.classify _ s n big
  intro d G t c p h top held
  have size : t.card=8 := by
    obtain ⟨_,_,_,z⟩ := held
    exact z.card.trans (Fintype.card_fin _)
  exact jobs c p h top size (roots Duo08.accepted c p
    (completeBooks (by decide) Duo08.accepted c p h top size held))

end Global27.Envelope.Layout08
