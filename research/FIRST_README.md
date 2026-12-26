# Lean research supplement

This directory extends the restored 4.36.0 supplement at commit
[`a3f20f3`](https://github.com/u5n/maxdet-27-29/tree/a3f20f3894d70b7e2d891f12c4db428635447a51).
The upstream source, paper, archives and both toolchain configurations
remain in their original locations. The historical top-level arithmetic
project has a different toolchain. These proofs use the
[toolchain](../supplements/MaxDetLean/lean-toolchain),
[Lake configuration](../supplements/MaxDetLean/lakefile.toml) and
[pinned manifest](../supplements/MaxDetLean/lake-manifest.json)
from the matrix project. Mathlib is pinned at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The principal outstanding goals are the unconditional assertions
`Exact.Optimal 27 13293406466724593664` and
`Exact.Optimal 29 1188957517256767569920`. The equality classification
at order 27 is a further claim. See [STATUS.md](STATUS.md) for dated
milestones. Earlier entries refer to intermediate versions.

## Rebuild from a fresh extraction

Use Python 3.11 or later and Lean's elan toolchain manager. Lean must
be able to resolve the pinned dependencies. Its installed prefix
must include the official `src/lean/LeanChecker.lean` for the optional
independent replay. Allow time and disk space for Mathlib and the
large proof inputs. Choose one of the following runs from the repository root.

```sh
# Build the dependencies of audit/Main.lean and audit the theorem types.
bash research/verify.sh --headline

# Build the full research tree and all 32 upstream modules, then audit.
bash research/verify.sh

# Also perform a second kernel pass in a fresh process for each module.
bash research/verify.sh --replay
```

The full audit in [Full.lean](audit/Full.lean) imports all 945 local
matrix modules. The shorter [Main.lean](audit/Main.lean) audit imports
902 of them. Their reports are [full](logs/full.log) and
[headline](logs/headline.log). The script first checks original Git object IDs and the one source adaptation.
It runs `lake exe cache get` in the locked supplement. It neither updates
dependency pins nor writes to GitHub. The following commands show
how to select individual results after the source and cache checks.

```sh
cd supplements/MaxDetLean
lake env python3 -B ../../research/check.py --headline --list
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

The [regular full scan](logs/full-regular.log) finished with success.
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

* [The theorem audit](audit/Full.lean) lists main declarations and
  prints their dependencies.
* [Order 27 archive](Archive27/README.md) explains index 2761,
  the local obstructions and the distinction between a finite list
  and a generation proof.
* [Order 29 archive exceptions](Archive29/README.md) and
  [the combined list](Catalogue29/Archive.lean) explain the one-sided
  pair test. The orientation is explicit in
  [Catalogue29/Smaller.lean](Catalogue29/Smaller.lean).
* [Full order-29 threshold theorem](Upper29/Result.lean) uses a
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
python3 -B research/audit/replays.py
python3 -B research/Joint/Majority/check.py --table-only
python3 -B research/Joint/check_separators.py
~~~

The first command checks all listed source files and logs after extraction.
The second command reproduces the source inventory and replay summary,
then checks the scope of the 50 reports and the two open goals against
the logs. The replay index reads historical pass lines with their source hashes.
It performs no new kernel checks. For a fresh pass use the replay commands
above. After the full build, the additional Linux-specific command
`python3 -B research/audit/objects.py` reads each local 4.36.0 object
file, inventories its exported axiom information and compares the
names in the recorded full report. For the staged build we
supplied separate `--dest` and `--upstream` directories. This diagnostic
requires trusted local compiler output and is supplementary to the
direct Lean checks.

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

For the order-27 external searches, see
[the detailed instructions](Order27/deeper/README.md).
