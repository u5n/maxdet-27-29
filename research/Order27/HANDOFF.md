# Order 27 proof guide

## Reading the results

Use [Residual.lean](Residual.lean) for the precise Lean signatures. The names in this directory live in `Order27`. Source inputs are the archived project, its `Exact` supplement, and the new [Archive27](../Archive27/README.md) group. The results here use no assumption that either historical enumeration covered all Gram matrices.

Write $R=198087192576$, $D(G)=4\det(G)/4^j$ for an order-$j$ arithmetic relaxation, and $k=|\det(X)|/2^{26}$ for an order-27 sign matrix. The full Gram has $D(XX^T)=k^2$. Two-sided normalization means every row product and every column product is $+1$. The upstream `Exact.normalise` achieves this without changing the absolute determinant.

[PairBound.upper](Residual.lean) gives the unconditional bound $k\le203133168717$. [Four.deletion_iff](Deletion.lean) classifies normalized sign matrices above or at $R$ if either Gram becomes a disjoint union of cliques after a single principal deletion. Here entries 3 encode edges and entries $-1$ encode nonedges. Under this hypothesis $k=R$, and both Grams are simultaneous permutations of the $6+7+7+7$ block model. The corresponding assertion for all sign matrices attaining the record, and the global upper bound $k\le R$, remain open in this Lean development.

## Residual problem

[Residual.lean](Residual.lean) proves `Order27.optimal_iff_empty`. The global record claim holds if and only if there exists no normalized sign matrix $X$ with scale $R<k\le203133168717$ satisfying both copies of `ResidualSide`. In particular `optimal_if_empty` takes exactly that one premise. The missing assertion is the emptiness of this family.

The two copies check each orientation against `Exact.Candidate`, `Exact.Safe` and `Exact.Match`, retain the alphabet and the special upper bounds when an exceptional pair occurs, exclude the original archive by `Archive27.Listed`, and require failure of the single-deletion condition.

## Mathematical dependencies

- [Schur](Schur.lean), [Coordinates](Coordinates.lean), [RankOne](RankOne.lean) and [Growth](Growth.lean) provide the rational matrix identities, a Hadamard bound by successive principal deletions, and strict growth by cloning a row and column. [Extremum](Extremum.lean) proves the block reduction from the upstream paper, Lemma 2.1, for every $0\le j\le n=4h+3$ with $h>0$. The simultaneous permutation into a sorted partition is proved in [Partition](Partition.lean). The new development uses a rank-one downdate in place of the spectral estimate in the paper.
- [Correction](Correction.lean) and [Exceptions](Exceptions.lean) cover Proposition 2.2. [OneException](OneException.lean) improves the number of unordered exceptional pairs to at most one at or above the record, even in the unfactored positive-definite relaxation. [Witnesses](Witnesses.lean) gives exact attainability for each prescribed exceptional entry. The extremal values are $40420537762168229068800$ for $-5$ and $40117198483591004160000$ for 7, in units of $4^{26}$. These are relaxation witnesses. No sign factorization is inferred.
- The arithmetic maximum has block lengths $(5,5,5,4,4,4)$. Excluding the clustered locus, the single-deletion locus and the two-deletion locus in turn gives the three successive maximizers obtained by deleting one internal edge from each of one, two and three distinct four-vertex cliques. The normalized determinants are $41723763250933876654080$, $41498502183737125502976$ and $41263084233164281872384$. See [Sharp](Sharp.lean), [DuoGlobal](DuoGlobal.lean) and [Residual](Residual.lean) for the orbit theorems. An increasing step retaining a common principal submatrix of order 26 is sufficient to pass from each restricted maximum to the next finite search.
- [FourSearch](FourSearch.lean), [FourProof](FourProof.lean) and [FourWalk](FourWalk.lean) reduce single extensions to multiplicities within cells. A cell of size $r$ is described by counts $(t,m,s)$ for $3,-5,7$, leaving $r-t-m-s$ copies of $-1$. Equal-size cells can be sorted. A local obstruction at 3 and the exact square condition are tested before label lookup. The arithmetic walk has a proof of coverage and 152 closed leaves in 31 files. The separate [binding step](Bindings.lean) verifies every entry under the supplied permutation.
- [deletion.tsv](deletion.tsv) gives the 68 destinations of the single-extension proof. The final coordinate is the added vertex. Permutations are zero-based, from the canonical extension into its destination. Two labels go to the target, 41 to 40 distinct numbered archive rows, and 25 to 22 additional matrices. Their column obstructions are obtained from specific theorems in `Archive27`. The original archive is provenance for these particular matrices. Coverage of the label search is proved independently. The 22 extra matrices need not pass all of the upstream tests.
- Ordered ordinary pairs are encoded by the four letters of $2y-x$. The second extremum requires 19 labels, including two orderings of the same extremal pair. In the three-extension calculation, the loop first bounds each profile using the best individual energy, next bounds the three pair minors, then tests the determinant through a condensation identity. A table of 144 pair certificates detects branches reducible to the preceding deletion locus. The third relaxation value is strictly between consecutive integer squares. A separate two-column square check at that threshold yields 12 ordered labels requiring column obstructions. See [PairTransfer](PairTransfer.lean) and [PairExcluded](PairExcluded.lean). This avoids evaluating all two-column cases at the much lower Tamura threshold.
- [BalanceFinal](BalanceFinal.lean) classifies the sharp full-order relaxation for every $h>0$. The proof handles ties in the two-part balancing move, excludes more than seven parts, and compares the remaining shapes by exact polynomial arithmetic in 147 residue classes for $h\ge15$. For $n=7$ the unique winning number of parts is five. For $n=11$ five and six tie. For $15\le n\le59$ it is six, and for $n\ge63$ it is seven. Each shape is as balanced as possible. The precise 59/63 boundary and the tie at 11 are determined by the Lean arithmetic.
- [LocalForms](LocalForms.lean) and [LocalBlock](LocalBlock.lean) give a character-parametric obstruction to rational square Gram decompositions. The proof uses an invariant in $\mathbb Z/4$ for positive rational diagonal forms, built from binary changes of variables. It uses no external quadratic-form equivalence oracle. [LocalStrict](LocalStrict.lean) checks the actual discrete maximum for $n<511$, where only orders 91, 147 and 399 leave squares. The characters at 11, 3 and 11 respectively exclude those three cases.
- [SmoothValue](SmoothValue.lean) and [SmoothCohn](SmoothCohn.lean) compare with the unrounded seven-part expression for $n\ge63$. Equality of the discrete and continuous expressions forces $7\mid n$. A rational square Gram factorization at that value forces $n=112t^2\pm28t+7$. Existence at order 511 is not established.

[Frontier.lean](Frontier.lean) formalizes the reduction for every $r\ge1$. On the high relaxation, a determinant bound for $d=r$ holds for all $d\ge r$ and becomes strict for $d>r$. If the exact layer is empty, all high relaxations have $d<r$. The namespace `Order27.Frontier` contains `maximize`, `cap_iff`, `strict` and `all_within_iff`. The module is independent of the final residual theorem.

## Terminal source layout

The two generated tails [TriChecked.lean.inc](TriChecked.lean.inc) and [TriColors.lean.inc](TriColors.lean.inc) are retained as independent generator outputs. Their declarations are also included verbatim between markers in [Residual.lean](Residual.lean), reducing repeated cold imports. The data verifier checks the fragment bytes, the imports and both marked sections. No code generation is needed to compile the source. The other 218 modules are separate compilation units.

## Reproducibility and trust

The [timeline](TIMELINE.md) separates the recorded build and kernel replay from the external calculations.

Use Lean 4.36.0 with the upstream Mathlib lock as described in the research root. The repository-level command from `supplements/MaxDetLean` is

```sh
lake env python -B ../../research/check.py --group Order27 --replay
```

The following alternative uses one kernel process per group. Use it from the same directory with a fresh build directory or after compiling the group from source.

```sh
lake env python -B ../../research/check.py --group Order27
for group in ../../research/Order27/logs/replay/*.txt
do
    lake env python -B ../../research/replay_batch.py --modules "$group" || exit 1
done
```

The [strict build](logs/build.log) lists 219 successful modules. The [independent replay groups](logs/replay/) cover 219 of them. The loop above replays exactly those groups. The [printed declarations and dependencies](logs/axioms.log) include 82 actual `#print axioms` results. A [separate metadata check](logs/exported.log) reads the pinned Lean compiler's exported axiom tables, scans 4955 records, lists 82 selected names and agrees on all 82 printed declarations. Every recorded dependency is among the three standard axioms. Another 8 private auxiliary constants lack separate export records and are individually named. This metadata check does not invoke the kernel. It relies on the pinned 64-bit Linux object format and is only a cross-check. After a clean build, run it from the repository root as follows.

```sh
python -B research/Order27/exported_axioms.py research/.build \
    --modules research/Order27/logs/compiled.txt \
    --compare research/Order27/logs/axioms.log \
    --select $(cat research/Order27/logs/selected.txt)
```

The standard driver compiles dependencies, then uses one process per replay. This handoff also provides a grouped replay record. The pinned Lean kernel receives the constant map of each module in topological order under a shared external import environment. The batch driver rejects a target already present in that environment. [replay_batch.py](../replay_batch.py) contains the exact harness. The [data log](logs/verify.log) records a separate external consistency check. The data script does not produce Lean proof obligations. All 95 generated source files are already supplied and each relevant search is checked again by kernel reduction.

From the repository root, run the following for data regeneration, including the archive distance diagnostic.

```sh
python -B research/Order27/verify.py --histogram --generate
python -B research/Order27/regular_check.py
python -B research/Order27/deeper/verify.py
python -B research/Order27/deeper/cographs.py
python -B research/Order27/deeper/review.py
```

The generation step uses a temporary working copy. The command requires C++20, GMP and OpenMP for the 12 auxiliary pair certificates. The archived `columns.cpp` is included with its entry point renamed to reuse the inverse and profile reader. The unused renamed function triggers a compiler warning about falling through a non-void function. It is never called by the certificate generator. No object code from it enters the Lean proof.

## Separate, non-Lean obstruction

[REGULAR.md](REGULAR.md) gives a mathematical argument plus an [exact finite Python check](regular_check.py). Using the compiled exceptional-pair and one-deletion results, it restricts $\mathbf1^TG^{-1}\mathbf1$ to the open interval $(27/25,3)$ for both normalized Grams at or above the record. A sign vector with constant absolute image under the sign matrix or its transpose is impossible. It also excludes the possibility that either Gram has a sign eigenvector, by reducing to a weighted graph and checking a triangle threshold. Nine distinct normalized determinant values survive the high cutoff in the finite search and all fail the square test. See the [output](logs/regular-check.log). These additional arguments are outside Lean. No compiled theorem needs them.

## External extension to deeper layers

The [supplementary argument](deeper/README.md) determines the sharp relaxation bounds and orbits at deletion distances at least four, five and six. It excludes exact distance two for either Gram of every normalized sign matrix with $k\ge R$. It also gives $k\le201180868465$ by a separate square scan in layers three through five above the sixth relaxation value. The coverage argument for these extra layers is ordinary mathematics with exact Python and C++ calculations. It is outside Lean. See the [log](deeper/check.log), [square test destinations](deeper/coverage.tsv) and [explicit repeated archive entries](deeper/repetitions.tsv).

## An induced path on each side

The [external cograph classification](deeper/COGRAPHS.md) covers the entire $P_4$-free subclass at the record threshold, including graphs with a single exceptional nonedge. In a normalized sign matrix with $k\ge R$, the absence of an induced path on four vertices from either 3-graph forces $k=R$ and both standard Grams. Every hypothetical improvement must therefore exhibit this induced path on both sides. Combined with the external deletion argument, both minimum deletion distances must be at least three.

The [exact cotree calculation](deeper/cographs.py) uses upper envelopes of linear forms in both directions. It yields 1,682,319 ordinary high isomorphism classes, 995,512 high exceptional presentations with repetitions allowed, and 564 squares in total. There are 471 local obstructions, 92 concrete excluded archive matches, and one standard representative. See the [log](deeper/cograph-check.log), [square matrices](deeper/cograph-squares.tsv) and [maxima by deletion distance](deeper/cograph-maxima.tsv). For a quick audit of terminal data across both searches, [review.py](deeper/review.py) eliminates in reverse order with rational arithmetic and checks 1,942 deletion and 564 cograph presentations, 99 repeated archive indices and 11 explicit leaders. See its [output](deeper/review.log). This audit is independent of the enumeration and does not check pruning. Neither external method is part of the formal proof.

## Remaining work and cost

An exact external hitting-set diagnostic over the 3,868 numbered archive rows gives the following distribution. A forbidden set consists of one exceptional pair or the three vertices of an induced two-edge path in the 3-graph.

| Minimum deletions | Rows | Highest recorded $k$ |
|---:|---:|---:|
| 0 | 1 | 198087192576 |
| 1 | 40 | 200808170496 |
| 2 | 401 | 201715163136 |
| 3 | 1248 | 201674852352 |
| 4 | 1369 | 200344596480 |
| 5 | 636 | 199981799424 |
| 6 | 125 | 199271741760 |
| 7 | 44 | 198940250880 |
| 8 | 4 | 198526204800 |

The table counts archived rows. It places no upper bound on the deletion distance of an arbitrary unlisted high candidate. A direct expansion of the deletion calculation at the record cutoff grows rapidly. The large cases are concentrated at deletion distances three through five in the existing archive. A route to global coverage would have to control large deletion distances first, or switch to a canonical principal-minor tree and prove all omitted branches harmless by reusable inequalities. Both approaches require a new certificate for missing coverage. A proof about the terminal rows alone cannot supply it.

## Attribution

- Haozun Huang, [The Hadamard maximal determinant problem at orders 27 and 29](https://doi.org/10.5281/zenodo.25535709), version 2.0.0. The present matrix normalization, the partition extremum, the exceptional-edge argument, and the supplied integer archive follow the project. The two-point tests in this directory are specialized to clustered cores. The proof does not presume the external tree or the archive is exhaustive.
- H. Ehlich, [Determinantenabschätzungen für binäre Matrizen mit $n\equiv3\pmod4$](https://doi.org/10.1007/BF01109911), *Mathematische Zeitschrift* 84 (1964), 438–447.
- J. H. E. Cohn, *Almost D-optimal designs*, *Utilitas Mathematica* 57 (2000), 121–128. H. Tamura, [D-optimal designs and group divisible designs](https://doi.org/10.1002/jcd.20103), *Journal of Combinatorial Designs* 14 (2006), 451–462.
- For the historical attribution of the divisibility condition and the order-511 obstruction, see P. Browne, R. Egan, F. Hegarty and P. Ó Catháin, [A Survey of the Hadamard Maximal Determinant Problem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p41/pdf), *Electronic Journal of Combinatorics* 28(4) (2021), P4.41, Theorem 28 and the discussion following it. The boundary phrasing in that survey overlaps at 59. The code uses the exact discrete comparisons.

The proof terms, partition comparison certificates, deletion searches, and local obstruction code in this directory were written for this workspace. Historical results are attributed for context. No priority claim is made.
