import Cover.Ascent
import Cover.Reports
import Cover.Live
import Cover.PoolCheck

/-!
The original optimum statement is checked as a whole by the audit.
No assumptions are made here about the contents of a particular
catalogue or about the direction in which a given matrix is presented.
-/
namespace Upper29.Cover.Ends.Fast
open Exact Matrix

theorem residual_task {X : Sq 29} (s : Signs X) (high : cut < X.det.natAbs) :
    ∃ Y : Sq 29, Y.det.natAbs = X.det.natAbs ∧ Potential Y ∧
      ∃ t ∈ (report proved).tasks, t.failed Y :=
  (report proved).counterexample passed pool_cleared s high

theorem optimum_of_checks (ok : checks (report proved).tasks = true) :
    Exact.Optimal 29 1188957517256767569920 :=
  (report proved).optimal passed pool_cleared ok

private theorem no_checks {list : List Task} (h : list.length = 0) :
    checks list = true := by
  cases list with
  | nil => rfl
  | cons _ _ => simp at h

theorem optimal : Exact.Optimal 29 1188957517256767569920 :=
  optimum_of_checks (no_checks (remaining proved))

end Upper29.Cover.Ends.Fast
