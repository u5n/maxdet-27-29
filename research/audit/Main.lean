import Order27.Residual
import Order27.BalanceFinal
import Archive27.ClusterBridge
import Order29.Residual
import Panel26.Hull.Sharp
import Tetra.Sharp
import Cover.Conclusion
import Global27.Checkpoint
import Global27.Clustered
import Global27.Exchange
import Global27.Harvest
import Global27.Layout08
import Global27.Span
import Global29.Column
import Global29.ColumnSet6680
import Global29.Schur47
import Lean

/-!
# Headline theorem audit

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

#check Global27.fast_optimal
#print axioms Global27.fast_optimal
#check Global27.fast_rigidity
#print axioms Global27.fast_rigidity
#check Global27.Width.bound
#print axioms Global27.Width.bound
#check Global27.Width.two_bases
#print axioms Global27.Width.two_bases
#check Global27.Checkpoint.count
#print axioms Global27.Checkpoint.count
#check Global27.Checkpoint.every
#print axioms Global27.Checkpoint.every
#check Global27.Checkpoint.compute_optimal
#print axioms Global27.Checkpoint.compute_optimal
#check Global27.Checkpoint.compute_rigidity
#print axioms Global27.Checkpoint.compute_rigidity
#check Global27.Checkpoint.verify_optimal
#print axioms Global27.Checkpoint.verify_optimal
#check Global27.Envelope.Tail.upper
#print axioms Global27.Envelope.Tail.upper
#check Global27.Envelope.density
#print axioms Global27.Envelope.density
#check Global27.Envelope.pair_bound
#print axioms Global27.Envelope.pair_bound
#check Global27.Envelope.roots
#print axioms Global27.Envelope.roots
#check Global27.Envelope.from_roots
#print axioms Global27.Envelope.from_roots
#check Global27.Envelope.Panel08.count
#print axioms Global27.Envelope.Panel08.count
#check Global27.Envelope.Panel08.maximum
#print axioms Global27.Envelope.Panel08.maximum
#check Global27.Envelope.Panel08.verify
#print axioms Global27.Envelope.Panel08.verify
#check Global27.Envelope.Panel08.classify
#print axioms Global27.Envelope.Panel08.classify
#check Global27.Envelope.Duo08.heads
#print axioms Global27.Envelope.Duo08.heads
#check Global27.Envelope.Duo08.pairs
#print axioms Global27.Envelope.Duo08.pairs
#check Global27.Envelope.Duo08.every
#print axioms Global27.Envelope.Duo08.every
#check Global27.Envelope.Duo08.verify
#print axioms Global27.Envelope.Duo08.verify
#check Global27.Envelope.Layout08.count
#print axioms Global27.Envelope.Layout08.count
#check Global27.Envelope.Layout08.every
#print axioms Global27.Envelope.Layout08.every
#check Global27.Envelope.Layout08.verify
#print axioms Global27.Envelope.Layout08.verify
#check Global27.Envelope.Layout08.classify
#print axioms Global27.Envelope.Layout08.classify
#check Global27.Envelope.both_eight
#print axioms Global27.Envelope.both_eight
#check Global27.Envelope.Panel07.count
#print axioms Global27.Envelope.Panel07.count
#check Global27.Envelope.Panel07.maximum
#print axioms Global27.Envelope.Panel07.maximum
#check Global27.Envelope.Panel07.verify
#print axioms Global27.Envelope.Panel07.verify
#check Global27.Envelope.Panel07.classify
#print axioms Global27.Envelope.Panel07.classify
#check Global27.Envelope.Rise.lift
#print axioms Global27.Envelope.Rise.lift
#check Global27.Envelope.Rise.count
#print axioms Global27.Envelope.Rise.count
#check Global27.Envelope.Rise.first
#print axioms Global27.Envelope.Rise.first
#check Global27.Envelope.Rise.pairs
#print axioms Global27.Envelope.Rise.pairs
#check Global27.Envelope.Rise.established
#print axioms Global27.Envelope.Rise.established
#check Global27.Envelope.Rise.maximum
#print axioms Global27.Envelope.Rise.maximum
#check Global27.Envelope.Rise.both
#print axioms Global27.Envelope.Rise.both
#check Global27.Envelope.Rise.optimal
#print axioms Global27.Envelope.Rise.optimal
#check Global27.Envelope.Rise.captures
#print axioms Global27.Envelope.Rise.captures
#check Global27.Envelope.Rise.positions
#print axioms Global27.Envelope.Rise.positions
#check Global27.Envelope.Rise.controls
#print axioms Global27.Envelope.Rise.controls
#check Global29.orient
#print axioms Global29.orient
#check Global29.Fits.strict
#print axioms Global29.Fits.strict
#check Global29.reduce26
#print axioms Global29.reduce26
#check Global29.Matching.no_rows
#print axioms Global29.Matching.no_rows
#check Global29.Matching.reject44
#print axioms Global29.Matching.reject44
#check Global29.Jacobi.alive
#print axioms Global29.Jacobi.alive
#check Global29.Schur.reject
#print axioms Global29.Schur.reject
#check Global29.Column.exclude
#print axioms Global29.Column.exclude
#check Global29.Column.legal6680
#print axioms Global29.Column.legal6680
#check Global29.Schur.reject8
#print axioms Global29.Schur.reject8
#check Global29.Schur.reject47
#print axioms Global29.Schur.reject47
#check Global29.Short.alive
#print axioms Global29.Short.alive
#check Upper29.Cover.coverage26
#print axioms Upper29.Cover.coverage26
#check Upper29.Cover.Sprint.flows
#print axioms Upper29.Cover.Sprint.flows
#check Upper29.Cover.Filter.retain27
#print axioms Upper29.Cover.Filter.retain27
#check Upper29.Cover.Ends.passed
#print axioms Upper29.Cover.Ends.passed
#check Upper29.Cover.Ends.to_core
#print axioms Upper29.Cover.Ends.to_core
#check Upper29.Cover.OddLift.labels_length
#print axioms Upper29.Cover.OddLift.labels_length
#check Upper29.Cover.OddLift.labels_rejected
#print axioms Upper29.Cover.OddLift.labels_rejected
#check Upper29.Cover.Ends.pool_cleared
#print axioms Upper29.Cover.Ends.pool_cleared
#check Upper29.Cover.Ends.deck_length
#print axioms Upper29.Cover.Ends.deck_length
#check Upper29.Cover.Ends.deck_weight
#print axioms Upper29.Cover.Ends.deck_weight
#check Upper29.Cover.Ends.Fast.widen6255
#print axioms Upper29.Cover.Ends.Fast.widen6255
#check Upper29.Cover.Ends.Fast.widen6680
#print axioms Upper29.Cover.Ends.Fast.widen6680
#check Upper29.Cover.Ends.Fast.pass6255
#print axioms Upper29.Cover.Ends.Fast.pass6255
#check Upper29.Cover.Ends.Fast.pass6680
#print axioms Upper29.Cover.Ends.Fast.pass6680
#check Upper29.Cover.Ends.Fast.recovered6161
#print axioms Upper29.Cover.Ends.Fast.recovered6161
#check Upper29.Cover.Ends.Fast.recovered6654
#print axioms Upper29.Cover.Ends.Fast.recovered6654
#check Upper29.Cover.Ends.Fast.recovered6694
#print axioms Upper29.Cover.Ends.Fast.recovered6694
#check Upper29.Cover.Ends.Fast.pass6161
#print axioms Upper29.Cover.Ends.Fast.pass6161
#check Upper29.Cover.Ends.Fast.pass6654
#print axioms Upper29.Cover.Ends.Fast.pass6654
#check Upper29.Cover.Ends.Fast.pass6694
#print axioms Upper29.Cover.Ends.Fast.pass6694
#check Upper29.Cover.Ends.Fast.proved
#print axioms Upper29.Cover.Ends.Fast.proved
#check Upper29.Cover.Ends.Fast.remaining
#print axioms Upper29.Cover.Ends.Fast.remaining
#check Upper29.Cover.Ends.Fast.remaining_pairs
#print axioms Upper29.Cover.Ends.Fast.remaining_pairs
#check Upper29.Cover.Ends.Fast.residual_task
#print axioms Upper29.Cover.Ends.Fast.residual_task
#check Upper29.Cover.Ends.Fast.optimal
#print axioms Upper29.Cover.Ends.Fast.optimal

open Lean Meta
set_option maxHeartbeats 400000000 in
run_meta do
  let targets : List (Name × Nat × Nat) :=
    [(``Order27.optimal_if_empty,27,13293406466724593664),
     (``Order29.optimal_if_empty,29,1188957517256767569920),
     (``Global27.Checkpoint.compute_optimal,27,13293406466724593664),
     (``Upper29.Cover.Ends.Fast.optimal,29,1188957517256767569920)]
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
