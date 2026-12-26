# Research handoff, 26 December 2026 UTC

## The status of the original claims

This is an extension of [the archived research release](../README.md).
Keep its computer-assisted claims separate from the scope of the Lean
proofs in this distribution. The release states both maximum values
and an equality result at order 27. **The unconditional Lean versions
of Theorems A and B have not been completed.** The divisibility
corollary about the unrestricted maximum still needs a global
argument. No remote branch was changed.

Let $g(n)=\max_X|\det X|/2^{n-1}$ over sign matrices of order $n$.
The following intervals follow entirely from the matrix development
and the checked witnesses.

| Order | Attained $g$ lower bound | Unconditional Lean upper bound |
|---|---:|---:|
| 27 | 198,087,192,576 | 203,133,168,717 |
| 29 | 4,429,211,904,320 | 4,747,561,509,942 |

The upper bounds implement different methods. They should not be
read as improvements over the most competitive historical numerical
upper bounds. In particular Brent et al. give the stronger ordinary
strict threshold $329\cdot7^{12}$ at order 29. The value of the
second row here is a full Lean generation and rejection argument at
the higher threshold $343\cdot7^{12}$. See the
[literature audit](literature/AUDIT_zh.md), including the original
references, search dates, computational provenance, and limitations.

The [theorem audit](audit/Full.lean) checks the full type and the
body under binders separately. The actual
[log](logs/full.log) reports `optimalType=false`,
`standardAxioms=true`, `binders=1`, `bodyOptimal=true` for each
of `Order27.optimal_if_empty` and `Order29.optimal_if_empty`. Lean
accepted the two implications. The optional stronger gate then
returned 1 as designed. The single premise in each case is the
emptiness of a concrete family of normalized sign matrices.
Neither premise was asserted as an axiom. The equivalent
statements `optimal_iff_empty` make the remaining burden explicit.

## Where to work next

1. **Complete a useful finite bridge.** For rank four at order 29,
   the target [Tetra.Coverage](Tetra/Sharp.lean) has exactly the
   scope required by `Tetra.four_sharp_if_covered`. The rank-three
   case is complete. The 67 types and all 4,489 ordered pairs
   already have a formal matrix realization theorem. The missing
   step is generation at and above $315\cdot7^{12}$, including
   the flat case. [Tetra](Tetra/README.md) supplies the proof plan,
   independent cross-checks and exact arithmetic. The spectral
   estimates in [Energy](Energy/Result.lean) are reusable.
2. **Order 27 needs generation at the actual threshold.**
   [ResidualSide](Order27/Residual.lean) enforces a small alphabet
   on both sides, at most one exceptional unordered pair, arithmetic
   compatibility, failure of one-deletion clustering and exclusion
   from the checked list. The [archived decisions](Archive27/README.md)
   cover 3,868 labels. Only index 2761 works. At least 99 labels
   have an explicit permutation to an earlier one. Coverage must
   allow repetitions and simultaneous relabelling. A generator that
   covers either Gram would suffice for strict improvements.
   For equality, either side in the list also suffices by two-sided
   rigidity. The formal upper bound alone would not imply this
   classification. The [external appendix](Order27/deeper/README.md)
   reaches $201180868465$, proves rigidity through two deletions
   and supplies witnesses for the fourth through sixth relaxation
   layers. A positive definite nonsquare example at distance ten
   above the record shows why extrapolation from the largest
   distance in the archive is unsafe. Prioritize a checked Schur
   extension with a square test and the local exclusions.
   The [induced path theorem](Order27/deeper/COGRAPHS.md)
   offers another starting point. Above the witness each side
   must contain an induced four-vertex path in the graph of
   entries equal to 3. The cotree calculation is external.
3. **Order 29 needs oriented coverage.** For a normalized
   $X$, compare multiplicities of equal columns in
   $A=XX^{\mathsf T}-28I$ and $B=X^{\mathsf T}X-28I$.
   Orient so the maximum multiplicity on the row side is no
   greater than on the column side. The million-entry
   [rejection theorem](Catalogue29/Archive.lean) covers membership
   on that chosen side. Membership of only the other side is
   insufficient for this particular theorem. Do not interpret
   the result as a proof that every archived Gram separately
   has no sign decomposition. A strict improvement in
   [Order29.Residual](Order29/Residual.lean) would be outside
   that list on the chosen side, have at least seven distinct
   shifted rows on each side, and obey both panel limits.
   The normalized value is in
   $(320\cdot7^{12},343\cdot7^{12})$. It need not be a multiple
   of $7^{12}$ without additional assumptions.
4. **For a shorter structural target** use [Joint.Empty](Joint/Sum.lean).
   With $f,t$ the two maximum multiplicities, $f+t\ge35$ implies
   shifted rank at most six. The unconditional Lean bound is
   [40](Joint/Universal.lean). To reach 36 it suffices to exclude one side of
   multiplicity at least 18 and at least seven distinct shifted rows
   at the record or above. The [one-sided inverse test](Joint/README.md)
   leaves just 920 such compressed candidates to exclude with
   explicit modular certificates. The stronger
   [majority version](Joint/Majority/README.md) starts at 15 and
   uses 1,196 certificates, including one integer separating
   polynomial. Formalize exact inverse identities, the quadratic
   domain, and the sum of the second moments independently of
   pivot generation. This would give the sharp combined
   multiplicity 36, attained by the Solomon pair, and an
   upper bound of 34 for any strict improvement. It would leave
   all smaller sums in the unrestricted problem.
5. **Budget for the generation tree itself.** The upstream
   [pilot measurements](pilot/README.md) show 3,074, 417,008
   and 66,017,760 attempted terminal profile pairs at multipliers
   343, 336 and 329. These are C++ counters. A direct extension of
   the existing 125-page upper-bound proof is unlikely to scale well.
   Try a verified two-vertex terminal test, checked symmetry
   transport and a canonical quotient before producing huge
   certificates. A secondary objective is the power-of-seven
   divisibility question. At the present Lean upper bound the
   only possible normalized multiples of $7^{13}$ above the
   witness have coefficients 46, 47 or 48. Excluding just these
   target values would prove nondivisibility without settling
   the exact maximum. [Divisibility.lean](Joint/Divisibility.lean)
   proves the precise reduction. This would address the
   proposed divisibility pattern. Proving the exact valuation 12
   would still require a lower bound on the valuation itself.

## Additional results and provenance

* [Order27](Order27/README.md) contains both the general
  order-$4h+3$ extremal relaxation and the order-specific
  stability arguments. The stronger high-relaxation conclusion
  of at most one exceptional edge applies even to nonsquare
  determinants. The [fixed archive](Archive27/README.md) also
  supports exact classifications of the standard form's corner
  and row/column sum invariants. These invariants do not enumerate
  all equivalence classes of matrices.
* [Six29.precise](Six29/Result.lean) gives the exact record and
  Solomon block data if either normalized shifted Gram has at most
  six distinct rows. [Panel26](Panel26/Result.lean) and
  [Panel25](Panel25/Limit.lean) control the largest panel and a
  punctured orthogonality problem. See also the
  [fixed Solomon Gram census](Archive29/Census/README.md) for
  independent exhaustive external agreement with Brent's published
  counts, including the 4,918 H-classes. No assertion about
  other possible Grams at the record follows from that count.
* [Tetra.three_sharp](Tetra/Sharp.lean) proves the exact maximum
  $2^{28}\cdot315\cdot7^{12}$ under the rank-three restriction on
  the shifted row Gram alone. Neither normalization nor an archive
  hypothesis occurs in that statement. The broader rank-four
  result and [marked classification](Tetra/independent/Marked/README.md)
  use external computation. The classification additionally uses
  the established 487-class theorem at order 28. The
  [distance result](Tetra/independent/Marked/Distance.md) fixes both
  labelled Grams. This qualification matters for Hamming distance.
* The archive data and the starting reductions come from Huang's
  project. Spectral variance bounds, the older determinant
  constructions, the 28th-order classification and the column
  obstructions have earlier sources linked in the individual
  notes. The added formal proofs, reductions, implementations
  and cross-checks in this directory are this run's contribution.
  No claim about priority is made.

## Reproduction and evidence

Start with the [build guide](README.md) and
[source provenance](../source-record/README.md).
Use the pinned 4.36.0 matrix environment. A different toolchain
at repository level belongs to the historical arithmetic project.
This run used staged single-threaded builds, joining the compiled
objects for the final theorem audit. It was not a second uninterrupted
fresh rebuild of the entire directory. Compilation checked proof
terms with the Lean kernel. Replays were additional checks. See
[their index](logs/replay-index.log) and [object inventory](logs/objects.log).
The inventory is metadata. Logs of failed attempts are retained
where relevant, including a separate `Closure.Final` replay
terminated by signal 9. The `Joint.Sum` replay printed its pass
line, then I interrupted the process during cleanup following
sustained memory pressure. A later [clean run](logs/joint-replay.log)
successfully replayed all three modules including `Joint.Sum`. Large batch imports and repeated cold
Mathlib loads were the principal resource issues.

For a clean check do not reuse this run's objects. The ZIP omits
the installed compiler, downloaded caches and compiled objects.
It includes the lockfile, primary inputs and reusable generators.
The [delivery manifest](DELIVERY.sha256) covers all shipped files
other than itself. ZIP member times are normalized by the
[packager](package.py). Use the UTC logs for the actual sequence
of events.
