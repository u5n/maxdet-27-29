import Cover.Conclusion
import Lean

/-!
A stand-alone test for the original order-29 task. Import just the proof's
own dependency tree. Compare its whole type, inspect the reachable axioms
and check the same statement with every local definition expanded.
-/

#print Upper29.Cover.Ends.Fast.optimal
#print axioms Upper29.Cover.Ends.Fast.optimal

example :
    (∃ X : Matrix (Fin 29) (Fin 29) ℤ, (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      X.det.natAbs = 1188957517256767569920) ∧
    (∀ X : Matrix (Fin 29) (Fin 29) ℤ, (∀ i j, X i j = 1 ∨ X i j = -1) →
      X.det.natAbs ≤ 1188957517256767569920) :=
  Upper29.Cover.Ends.Fast.optimal

open Lean Meta
set_option maxHeartbeats 400000000 in
run_meta do
  let name := ``Upper29.Cover.Ends.Fast.optimal
  let decl ← getConstInfo name
  let target := mkApp2 (mkConst ``Exact.Optimal) (mkNatLit 29) (mkNatLit 1188957517256767569920)
  let raw ← isDefEq decl.type target
  let clean := (← Lean.collectAxioms name).all fun x =>
    [``propext,``Classical.choice,``Quot.sound].contains x
  let (binders,body) ← forallTelescope decl.type fun bs value => do
    return (bs.size, ← isDefEq value target)
  IO.println s!"{name} target=29 optimalType={raw} standardAxioms={clean} binders={binders} bodyOptimal={body}"
  unless raw && clean && body && binders == 0 do
    throwError "order 29 has no checked proof at the original cutoff"
