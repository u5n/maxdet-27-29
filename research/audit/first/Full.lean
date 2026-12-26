import Archive27.Transpose
import Archive29.Census.Structure
import Closure.Vanishing
import Exact
import Joint.Divisibility
import Order27.Frontier
import Order27.Residual
import Order27.BalanceFinal
import Archive27.ClusterBridge
import Order29.Residual
import Panel26.Hull.Sharp
import Tetra.Sharp
import Lean

/-!
# Theorem audit with all matrix modules imported

Compare the *whole type* with each intended optimum. Then separately
compare the body under all binders. This distinguishes an unconditional
result from a theorem with a remaining certificate or emptiness premise.
-/
#print Exact.Optimal
#print Exact.Upper
#print Exact.Attained

#check Exact.attained27
#check Exact.attained29
#check Order27.PairBound.upper
#check Upper29.global
#check Order27.Balance.equality_iff
#check Order27.Balance.sign_bound
#check Order27.Four.deletion_rigidity
#check Archive27.classify
#check Archive27.clustered_either_side
#check Catalogue29.archive_length
#check Catalogue29.archive_rejected
#check Catalogue29.no_pair
#check Panel26.sharp
#check Panel26.Hull.exact_panel
#check Panel25.at_most
#check Six29.sharp
#check Six29.precise
#check Overlap.twins
#check Overlap.list_three
#check Pivot.large_rank
#check Pivot.at_most
#check Pivot.twenty_one_other
#check Order27.optimal_iff_empty
#check Order29.optimal_iff_empty
#check Order27.optimal_if_empty
#check Order29.optimal_if_empty
#print Order27.ResidualSide
#print Order27.Residual
#print Order29.Residual

#print axioms Exact.attained27
#print axioms Exact.attained29
#print axioms Order27.PairBound.upper
#print axioms Upper29.global
#print axioms Order27.Balance.equality_iff
#print axioms Order27.Balance.sign_bound
#print axioms Order27.Four.deletion_rigidity
#print axioms Archive27.classify
#print axioms Archive27.clustered_either_side
#print axioms Catalogue29.archive_length
#print axioms Catalogue29.archive_rejected
#print axioms Catalogue29.no_pair
#print axioms Panel26.sharp
#print axioms Panel26.Hull.exact_panel
#print axioms Panel25.at_most
#print axioms Six29.sharp
#print axioms Six29.precise
#print axioms Overlap.twins
#print axioms Overlap.list_three
#print axioms Pivot.large_rank
#print axioms Pivot.at_most
#print axioms Pivot.twenty_one_other
#print axioms Order27.optimal_iff_empty
#print axioms Order29.optimal_iff_empty
#print axioms Order27.optimal_if_empty
#print axioms Order29.optimal_if_empty

#print Tetra.Coverage
#check Energy.budget27
#print axioms Energy.budget27
#check Energy.budget29
#print axioms Energy.budget29
#check Energy.budget4
#print axioms Energy.budget4
#check Trine.four
#print axioms Trine.four
#check Tetra.exact_pairs
#print axioms Tetra.exact_pairs
#check Tetra.Inverse.inverse
#print axioms Tetra.Inverse.inverse
#check Tetra.three_sharp
#print axioms Tetra.three_sharp
#check Tetra.four_sharp_if_covered
#print axioms Tetra.four_sharp_if_covered
#check Tetra.at_least_four
#print axioms Tetra.at_least_four
#check Trine.panel
#print axioms Trine.panel
#check Tetra.extremal_panels
#print axioms Tetra.extremal_panels

#print Joint.Empty
#print Joint.Possible
#print Joint.Nondivisible
#check Archive27.Contrast.Corner.twenty_one_examples
#print axioms Archive27.Contrast.Corner.twenty_one_examples
#check Types29.Census.Example.pair
#print axioms Types29.Census.Example.pair
#check Order27.Frontier.cap_iff
#print axioms Order27.Frontier.cap_iff
#check Joint.discrete
#print axioms Joint.discrete
#check Joint.total_six
#print axioms Joint.total_six
#check Joint.sharp_if_empty
#print axioms Joint.sharp_if_empty
#check Joint.universal
#print axioms Joint.universal
#check Joint.total_discrete
#print axioms Joint.total_discrete
#check Joint.at_thirty_eight
#print axioms Joint.at_thirty_eight
#check Joint.multiple_search
#print axioms Joint.multiple_search
#check Joint.nondivisible_iff
#print axioms Joint.nondivisible_iff
#check Joint.nondivisible_if_empty
#print axioms Joint.nondivisible_if_empty
#check Panel25.strict
#print axioms Panel25.strict

open Lean Meta
set_option maxHeartbeats 100000000 in
run_meta do
  let targets : List (Name × Nat × Nat) :=
    [(``Order27.optimal_if_empty,27,13293406466724593664),
     (``Order29.optimal_if_empty,29,1188957517256767569920)]
  for (name,n,d) in targets do
    let decl ← getConstInfo name
    let target := mkApp2 (mkConst ``Exact.Optimal) (mkNatLit n) (mkNatLit d)
    let raw ← isDefEq decl.type target
    let clean := (← Lean.collectAxioms name).all fun x =>
      [``propext,``Classical.choice,``Quot.sound].contains x
    let (binders,body) ← forallTelescope decl.type fun bs value => do
      return (bs.size, ← isDefEq value target)
    IO.println s!"{name} target={n} optimalType={raw} standardAxioms={clean} binders={binders} bodyOptimal={body}"
    unless clean && body && (if raw then binders == 0 else binders == 1) do
      throwError "theorem shape or dependencies changed unexpectedly"
