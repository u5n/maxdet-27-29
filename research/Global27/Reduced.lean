import Global27.Complete
import Global27.Primes
import Global27.Pivots

/-! # Full-rank candidate coverage after the fifteen local tests -/
namespace Global27
open Matrix Exact
open Order27 (liftQ candidate_factor)

variable {d k : ℕ} {L : List Block} {G X : Sq 27}

theorem Covers.keep (h : Covers L G) (c : Candidate G d) (tests : List Witt) :
    Covers (L.filter (fun g => screen tests g 27)) G := by
  obtain ⟨g,m,e,eq⟩ := h
  have pos : Place G Finset.univ (mat g 27) e := by
    refine ⟨e.injective,?_,fun i j => congrArg (fun M : Sq 27 => M i j) eq⟩
    intro k
    exact ⟨fun _ => e.surjective k,fun _ => Finset.mem_univ _⟩
  have gram := (candidate_factor c).reindex e
  change Order27.RationalGram (liftQ (G.submatrix e e)) at gram
  rw [eq] at gram
  exact ⟨g,List.mem_filter.mpr ⟨m,pass _ (pos.good c) gram⟩,e,eq⟩

def reduced := leaves.filter (fun g => screen primes g 27)

theorem all_candidates (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    Covers reduced G := (complete c hk).keep c primes

theorem row_covered (s : Signs X) (n : Normal X)
    (big : 13293406466724593664 ≤ X.det.natAbs) :
    Covers reduced (gram X) :=
  (normalized s n big).keep (candidate s n (fun z => by rw [z] at big;omega)) primes

theorem two_sides (s : Signs X) (n : Normal X)
    (big : 13293406466724593664 ≤ X.det.natAbs) :
    Covers reduced (gram X) ∧ Covers reduced (gram Xᵀ) :=
  ⟨row_covered s n big,row_covered (trans_sign s) (trans_normal n) (by rw [det_transpose];exact big)⟩

end Global27
