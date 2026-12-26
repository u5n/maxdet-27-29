import Cover.FilterKernel
import Global29.RankWalk

/-!
# Transport all survivors using 7-entry column storage

Some new columns have six or seven deviations. The sparse codec here
therefore permits seven entries in each column. Retain is the same
predicate used by the 26-point reduction.
-/
namespace Upper29.Cover.Filter
open Exact Matrix Global29

variable {r d i k : ℕ} {src dst : Layer} {X : Sq 29} {R : Set29}
    {w : Fin r → I} {xs : List ℕ}

theorem entry_ok (ok : entry src dst r i k = true) (c : Candidate (gram X) d)
    (fit : Fits X) (p : Presented (gram X) R (src.get i) w) : In dst r (gram X) R := by
  unfold entry at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    rw [ok.2] at p
    exact ⟨k/2,ok.1,w,p⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact False.elim (Mark.impossible ok.2 fit (p.place c ok.1.1 ok.1.2))

theorem checked (ok : check src dst r i xs = true) :
    Retain src dst r i xs.length := by
  induction xs generalizing i with
  | nil =>
    intro k lo hi
    simp at hi
    omega
  | cons x xs ih =>
    rw [check,Bool.and_eq_true] at ok
    intro k lo hi d X R w c fit p
    by_cases eq : i = k
    · subst k
      exact entry_ok ok.1 c fit p
    rw [List.length_cons] at hi
    exact ih ok.2 k (by omega) (by omega) c fit p

end Upper29.Cover.Filter
