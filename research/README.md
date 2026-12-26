# Lean research supplement

This directory extends the restored 4.36.0 supplement at commit
[`a3f20f3`](https://github.com/u5n/maxdet-27-29/tree/a3f20f3894d70b7e2d891f12c4db428635447a51).
The upstream computational sources and toolchains are unchanged.
The [baseline record](../source-record/README.md) preserves the versions of
the paper and edited files from that commit. The historical top-level arithmetic
project has a different toolchain. These proofs use the
[toolchain](../supplements/MaxDetLean/lean-toolchain),
[Lake configuration](../supplements/MaxDetLean/lakefile.toml) and
[pinned manifest](../supplements/MaxDetLean/lake-manifest.json)
from the matrix project. Mathlib is pinned at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The original targets are `Exact.Optimal 27 13293406466724593664` and
`Exact.Optimal 29 1188957517256767569920`. The second target has now
been proved unconditionally as
[`Upper29.Cover.Ends.Fast.optimal`](Cover/Conclusion.lean).
The first target still has an open coverage step. The equality
classification at order 27 is a further claim. Read the [current overview](../00-READ-ME-ZH.md)
or the [handoff](HANDOFF.md) for their status. The [first](STATUS.md)
and [second](ROUND2_STATUS.md) timelines describe the results as they
were obtained. Records from intermediate stages can become obsolete.

## Rebuild from a fresh extraction

Use Python 3.11 or later and Lean's elan toolchain manager. Lean must
be able to resolve the pinned dependencies. Its installed prefix
must include the official `src/lean/LeanChecker.lean` for the optional
independent replay. Allow time and disk space for Mathlib and the
large proof inputs. Choose one of the following runs from the repository root.

```sh
# Build only the original order-29 proof and run its stand-alone audit.
bash research/verify29.sh

# Build the dependencies of audit/Main.lean and audit the theorem types.
bash research/verify.sh --headline

# Build the full research tree and all 32 upstream modules, then audit.
bash research/verify.sh

# Also perform a second kernel pass in a fresh process for each module.
bash research/verify.sh --replay
```

The stand-alone [order-29 audit](audit/Order29.lean) imports
`Cover.Conclusion`. It also checks the statement for ordinary square
integer matrices with entries ±1, with the definitions of the
optimization problem expanded. Use `bash research/verify29.sh --existing`
to repeat the standalone checks after a matching build in the default
directory. The second standalone check in
[Uncached29.lean](audit/Uncached29.lean) traverses constants mentioned
by types and values starting from the final theorem, without consulting
the exported axiom summaries. It checks the assumptions directly and
records the source modules. Its [statistics](logs/round2/audit/uncached-stats.log)
distinguish local and external dependencies. It is a declaration walk,
separate from both elaboration and kernel replay.

The full audit in [Full.lean](audit/Full.lean) imports the complete
dependency graph in [all-modules.log](logs/round2/audit/all-modules.log).
The [direct output](logs/round2/audit/full.log) includes the original
two conditional declarations alongside both selected round-two targets
in [targets.json](audit/targets.json). The historical audits and their
logs remain available at [first](audit/first) and [full.log](logs/full.log).
Pass `--first` to select that scope. The script first checks original
Git object IDs and the one source adaptation.
It runs `lake exe cache get` in the locked supplement. It neither updates
dependency pins nor writes to GitHub. The following commands show
how to select individual results after the source and cache checks.

```sh
cd supplements/MaxDetLean
lake env python3 -B ../../research/check.py --headline --list
lake env python3 -B ../../research/check.py --group Global27.Checkpoint
lake env python3 -B ../../research/check.py --group Cover.Conclusion
lake env python3 -B ../../research/check.py --group Upper29.Result
lake env python3 -B ../../research/check.py --group Six29.Result
lake env python3 -B ../../research/check.py --group Archive27.Main
lake env python3 -B ../../research/check.py --headline
```

Each selection includes all local prerequisites in topological order.
The default output directory is `research/.build`. Change it with
`--dest /absolute/path`. For an independent check, start with
an empty output directory. Use `--from-module NAME` only for resuming
a partially completed run with unchanged inputs. Using `--existing`
assumes that the specified build products already match the sources.
The script checks the Lean version, verifies source manifests,
rejects a list of common escape hatches, passes
`-j1 -DElab.async=false -DwarningAsError=true`,
and stops on a failing subprocess. The source scan is a convenience
check. The theorem types, kernel validation and dependency lists are
the substantive checks.

The [first-round scan](logs/full-regular.log) is retained for comparison.
The combined audit checks the actual type of each named proof against
the closed target. A body underneath a premise is reported separately.
Append `--require-optimal` to request a nonzero exit if either named
constant still requires a premise. This is a regression test for future
work on the residual problems. For an already compiled full or headline
tree the test is

```sh
cd supplements/MaxDetLean
lake env python3 -B ../../research/check.py --existing --headline --require-optimal
```

## Additional kernel replay

After compilation, `check.py --existing --replay` uses the pinned
LeanChecker routine in a new process for each module. The checker
accepts the declarations of each target again over its imported
dependencies. This is a separate pass from compilation. The optional
`replay_batch.py` amortizes cold imports when checking many related
units. It reads the most private object data, rejects a preloaded
target, starts from the union of external imports, then submits each
target's constant map to `Kernel.Environment.replay` in dependency order.
It checks only the selected modules, unless `--with-deps` is specified.
Its log prints the exact target set.

```sh
cd supplements/MaxDetLean
lake env python3 -B ../../research/replay_batch.py --group Upper29.Steps
lake env python3 -B ../../research/replay_batch.py --group Six29.Scan
lake env python3 -B ../../research/replay_batch.py --group Pivot.Scan
```

Prefer smaller batches or fresh processes if RAM is limited. A batch
containing a target already loaded as a dependency of a non-target
import will deliberately fail. Choose a contiguous group in the
dependency graph, or use the fresh-process command.

## External checks, independent of the proof terms

Run these from the repository root. The regeneration scripts use
a C++20 toolchain and Python with NumPy. Leave Python assertions on.

```sh
python3 -B source-record/verify.py
python3 -B verify_release.py
python3 -B supplements/MaxDetLean/run.py --maps
python3 -B research/verify_rows.py
python3 -B research/regenerate.py --upper --archive
python3 -B research/regenerate_compression.py
python3 -B research/pilot/align.py
```

The first three commands concern the published release, including
permutations linking independent external computations. The next
compares 431,573,534 lower-triangle entries of order-29 Lean inputs
against the supplied gzip file using explicit labels and permutations.
Regeneration compares the generated sources and, where applicable,
uncompressed bytes. The proof terms do not import the results of
these scripts as hypotheses.

## Reading order

* [Order 29 at the exact cut](Cover/README.md) gives the proof map,
  from the choice of direction through two-border completion.
  [Finite terminal reports](Cover/Manifest.lean) explain the residual
  task list and its connection to the original optimum.
* [Order 27 generation](Global27/Checkpoint.lean) records a finite
  checkpoint with a universal property and the exact remaining test.
* [Updated sources](literature/round2.md) document the new searches.

* [The theorem audit](audit/Full.lean) lists main declarations and
  prints their dependencies.
* [Order 27 archive](Archive27/README.md) explains index 2761,
  the local obstructions and the distinction between a finite list
  and a generation proof.
* [Order 29 archive exceptions](Archive29/README.md) and
  [the combined list](Catalogue29/Archive.lean) explain the one-sided
  pair test. The orientation is explicit in
  [Catalogue29/Smaller.lean](Catalogue29/Smaller.lean).
* [First-round order-29 upper bound](Upper29/Result.lean) uses a
  fresh generation proof. See [terminal certificates](Upper29/Terminal/README.md)
  and [the pilot comparison](pilot/README.md).
* [Six-class result](Six29/Result.lean), [panel size bound](Panel26/Result.lean),
  [exact panel-constrained maximum](Panel26/Hull/Sharp.lean), and
  [puncturing one coordinate](Panel25/Limit.lean) give structural
  statements at the target threshold.
* [Signed projection lemma](Overlap/Main.lean),
  [rank divisibility](Overlap/Divisibility.lean) and
  [order-29 arithmetic](Overlap/Steps.lean) work without a full
  generation hypothesis.
* [Literature audit](literature/AUDIT_zh.md) lists search coverage,
  dates, primary records and the limits of the comparison.
* [Order 27 structural results](Order27/README.md) include the
  unconditional ceiling, exceptional entries, deletion distance
  and the general order-$4h+3$ relaxation. See also
  [the external extension](Order27/deeper/README.md).
* [Energy and rank three](Trine/README.md) and
  [the low-rank problem](Tetra/README.md) explain the unconditional
  rank-three optimum and the open Lean coverage step in rank four.
* [One large class](Joint/Majority/README.md) gives the
  computer-assisted sharp sum at the Solomon threshold.
* [Research handoff](HANDOFF.md) separates exact Lean statements,
  external computations and the remaining problems.

## Additional validation

From the repository root the following short checks use the shipped
files, require no Lean installation and make no network requests.

~~~sh
python3 -B research/package.py
python3 -B research/audit/check_logs.py
python3 -B research/check.py --list
python3 -B research/audit/replays.py --first
python3 -B research/audit/first_logs.py
python3 -B research/Joint/Majority/check.py --table-only
python3 -B research/Joint/check_separators.py
~~~

The first command checks all listed source files and logs after extraction.
The second command reproduces the source and build inventories,
compares the historical sources and object hashes and checks the
recorded type and axiom reports. The `--first` replay index covers
only the first round. Omit `--first` to include the new runs. Log comparison performs no new kernel checks.
For a fresh pass use the replay commands above.

[check_zip.py](audit/check_zip.py) separately verifies both example
matrices with fraction-free integer elimination and checks their Gram
determinants. It verifies all 9,647 source hashes and confirms the
historical imports. When supplied the delivery path it also decompresses
and checks every listed ZIP entry and its CRC without extracting files.

~~~sh
python3 -B research/audit/check_zip.py
python3 -B research/audit/check_zip.py ../03-maxdet-27-29.zip
~~~

See the [exact example outputs](logs/round2/audit/exact-examples.log).
These computations directly check attainment. They provide no upper bound.

After the full build, the additional Linux-specific command
`python3 -B research/audit/objects.py --compare research/logs/round2/audit/full.log`
reads each local 4.36.0 object file, inventories its exported axiom
information and compares the names in the recorded full report.
For the staged build we supplied separate `--dest` and `--upstream`
directories. This diagnostic requires trusted local compiler output
and is supplementary to the direct Lean checks.

## Replaying the selected proof modules

The [replay groups](audit/replay-groups) give the selected module
prefixes for the additional kernel passes in the second round. Run the
following after a full build into the default output directory. The
checker starts a fresh process for each selected module, loads the
unmodified `LeanChecker.replayFromImports` routine supplied with the
locked toolchain, and checks new declarations against their imports.

~~~sh
cd supplements/MaxDetLean
for batch in keys terminal Cover Global29 Global27 panels preflight; do
    read -ra modules < "../../research/audit/replay-groups/$batch.txt"
    lake env python3 -B ../../research/check.py --existing --replay --without-deps --group "${modules[@]}"
done
~~~

Use Bash for this loop. A prefix selects all nested modules as well.
The counts for the individual passes are in the [replay index](logs/round2/audit/replays.log).
For example, the terminal group covers both `Cover.Reports` and the
files under `Cover/Reports/`. The staged run used separate toolchain
paths and a custom `--dest`. The official build scripts intentionally
leave resource scheduling to the operator. Replaying all modules
in addition to compiling them takes substantially more time.

The archived [additional checks](logs/round2/audit/additional.log)
count successful returns with matching source hashes. Group memberships
can overlap. The time-limited `Global27` replay was incomplete. Only
modules that actually passed are credited. In all, 377 distinct
new modules passed the extra kernel replay, including all 22 reported
below. Adding the earlier 654 gives 1,031 distinct modules with matching
source hashes out of 9,647. The kernel had already
checked all the local modules during their initial elaborations.
For a second check using the elaborator, the [selected rebuild](audit/rebuild_keys.py)
uses each original dependency and writes the new object into a
temporary directory. It compares the resulting hash with that recorded
in [objects.log](logs/round2/audit/objects.log). All 22 selected objects
matched in the [recorded run](logs/round2/audit/rebuild.log).
This test is separate from rebuilding the entire project from scratch.
To repeat the comparison on Linux after a full default build, use the
same Lean release and architecture.

~~~sh
cd supplements/MaxDetLean
lake env bash -c 'export LEAN_PATH="$1/.build:${LEAN_PATH:-}"
  exec python3 -B "$1/audit/rebuild_keys.py"' _ "$(realpath ../../research)"
~~~

## Supplementary computational checks

The more expensive external computations have separate instructions and
software requirements. Their conclusions are independent of whether a
matching theorem has already been formalized.

~~~sh
python3 -B research/Tetra/verify.py --full --sanitize
python3 -B research/Joint/verify.py --sanitize --alternate
python3 -B research/Joint/Majority/check.py --sanitize --alternate
bash research/Archive29/Census/verify.sh
bash research/Tetra/independent/Marked/verify.sh --sanitize
bash research/Tetra/independent/Marked/all.sh
bash research/Tetra/independent/Marked/distance.sh
~~~

For the latest order-27 external computation and its exact correspondence
to all archived permutation classes, see [Global27](Global27/HANDOFF.md).
The earlier external searches have [separate instructions](Order27/deeper/README.md).
The order-29 terminal program was corrected after Lean rejected three
inputs. [The independent check](Cover/diagnostics/verify_offsets.py)
regenerates all additional records and compares the five updated files.
