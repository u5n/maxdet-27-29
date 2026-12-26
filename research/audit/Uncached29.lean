import Cover.Conclusion
import Lean

/-!
Walk the actual declaration graph from the final statement, taking
references from types and values in the kernel environment. This
diagnostic deliberately does not read the persistent axiom summaries.
It complements the ordinary elaborator and the separate kernel replays.
-/

open Lean

set_option maxHeartbeats 1000000000 in
run_meta do
  let env ← getEnv
  let kernel := env.checked.get
  let root := ``Upper29.Cover.Ends.Fast.optimal
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut counts : NameMap Nat := {}
  let mut edges := 0
  let mut total := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    total := total+1
    let some c := kernel.find? n | throwError "missing declaration {n}"
    if c.isUnsafe then throwError "non-kernel declaration {n}"
    if let .axiomInfo _ := c then found := found.insert n
    let some idx := env.getModuleIdxFor? n | throwError "no source module for {n}"
    let m := env.header.moduleNames[idx.toNat]!
    counts := counts.insert m (counts.getD m 0 + 1)
    for d in c.getUsedConstantsAsSet do
      edges := edges+1
      if !seen.contains d then todo := todo.push d
  IO.println s!"root {root}"
  IO.println s!"declarations {total} direct edges {edges} source modules {counts.toList.length}"
  for n in found.toArray.qsort Name.lt do
    IO.println s!"reachable axiom {n}"
    unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
      throwError "unexpected assumption {n}"
  for n in [``Exact.attained29, ``Upper29.Cover.Ends.passed,
      ``Upper29.Cover.Ends.Fast.remaining, ``Upper29.Cover.Ends.pool_cleared] do
    unless seen.contains n do throwError "not reached {n}"
    IO.println s!"proof uses {n}"
  for old in [`Order27.optimal_if_empty,`Order29.optimal_if_empty] do
    if seen.contains old then throwError "conditional endpoint reached {old}"
    IO.println s!"no reference to {old}"
  for (name,count) in counts.toList do
    IO.println s!"module {name} declarations {count}"
