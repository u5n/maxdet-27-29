import Catalogue29.Archive
import Lean

#check Catalogue29.archive_length
#check Catalogue29.archive_rejected
#check Catalogue29.no_pair
#check Catalogue29.optimal_if_covered
#print axioms Catalogue29.archive_length
#print axioms Catalogue29.archive_rejected
#print axioms Catalogue29.no_pair
#print axioms Catalogue29.optimal_if_covered
#print Catalogue29.Coverage

open Lean Meta
run_meta do
  let name := ``Catalogue29.optimal_if_covered
  let decl ← getConstInfo name
  let target := mkApp2 (mkConst ``Exact.Optimal) (mkNatLit 29) (mkNatLit 1188957517256767569920)
  let raw ← isDefEq decl.type target
  let clean := (← Lean.collectAxioms name).all fun x =>
    [``propext, ``Classical.choice, ``Quot.sound].contains x
  let (n,body) ← forallTelescope decl.type fun bs body => do
    return (bs.size, ← isDefEq body target)
  IO.println s!"{name} target=29 optimalType={raw} standardAxioms={clean} binders={n} bodyOptimal={body}"
  unless !raw && clean && n == 1 && body do
    throwError "unexpected conditional theorem"
