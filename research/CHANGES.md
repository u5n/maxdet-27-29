# Changes relative to the pinned Git tree

## Baseline and scope

The [origin check](../source-record/README.md) uses commit
[a3f20f3](https://github.com/u5n/maxdet-27-29/tree/a3f20f3894d70b7e2d891f12c4db428635447a51).
All 84 tracked blobs remain in the source tree. The release evidence
archive restored under `supplements/MaxDetLean` and the alternate
[Wide27](adapted/Closure/Wide27.lean) proof are explained in
[FIRST_CHANGES.md](FIRST_CHANGES.md). The build takes the adapted
copy at that one module name. The [comparison](adapted/verify.py)
checks the two declarations and their literal inputs.

The [first delivery](../00-FIRST-ROUND-ZH.md) records the earlier scope.
Its 945 matrix modules, split into 32 original names and 913 additional
modules, are retained without a change to their source hashes.
[frozen first audit sources](audit/first) and [first-round checks](logs)
refer to that stage. Historical progress statements in those files
have dates or refer to the stage at which they were written.

## Second round

| Path | Role |
|---|---|
| [Global27](Global27/README.md) | Complete generation procedure, label certificates, global restrictions on candidates and verified initial layers at the original cutoff |
| [Global29](Global29/HANDOFF.md) | Orientation by ranks, certificates at orders 26 and 27, obstructions from Jacobi, matching and odd vectors |
| [Cover](Cover/README.md) | Generation of the required principal blocks, restoration of both remaining borders and discharge of the resulting finite obligations |
| [literature/round2.md](literature/round2.md) | Follow-up search and limitations |
| [ROUND2_STATUS.md](ROUND2_STATUS.md) | Dated progress, including rejected certificate proposals and subsequent changes |
| [logs/round2](logs/round2) | Original compiler and discovery logs, including failed and superseded attempts |
| [logs/round2/audit](logs/round2/audit) | Final build evidence, local import graph, checked declarations, axiom output and gate results |

All files with a `.lean.gz` extension lie outside the audited proof
tree. They include abandoned approaches and extra proposals. They are
kept so that a researcher can reconstruct the experiments. They are
never needed to rebuild a matrix module.

## Verification changes

* [check.py](check.py) now knows the historical graph (`--first`) and
  reads current target names from [targets.json](audit/targets.json).
  The two literal orders and determinant values remain fixed.
* [second.py](audit/second.py) derives the root imports for the full
  audit from the actual local graph. [Full.lean](audit/Full.lean)
  includes the whole graph. [Main.lean](audit/Main.lean) restricts
  imports to the selected theorem families. The separate
  [order-29 check](audit/Order29.lean) also expands the target to raw
  square integer matrices, quantification over entries and an absolute
  determinant bound.
* [build_evidence.py](audit/build_evidence.py) connects final source
  hashes to successful compiler logs. Some logs recorded source hashes
  alone. Those rows have a dash in the build-time object digest field.
  The separate [post-build inventory](logs/round2/audit/objects.log)
  covers the final objects. [check_logs.py](audit/check_logs.py)
  checks these records offline. [first_logs.py](audit/first_logs.py)
  checks the earlier stage.
* [package.py](package.py) creates a deterministic, non-overwriting
  ZIP outside the source tree. It reads each compressed member back,
  checks its CRC and SHA-256 and compares the source inventory again
  before renaming the temporary file. The per-file manifest omits
  only itself. The archive does not contain a toolchain, Lake cache
  or compiled proof objects.

The new theorem
[`Upper29.Cover.Ends.Fast.optimal`](Cover/Conclusion.lean) has exactly the
original unconditional type. The order-27 result still requires a
generation check. The [standalone audit](audit/Order29.lean) checks
the order-29 type against a raw matrix statement. A separate
[uncached traversal](audit/Uncached29.lean) follows declaration
references in the kernel environment. [Its counts](logs/round2/audit/uncached-stats.log)
distinguish project modules from dependencies, separately from the
complete [local import graph](logs/round2/audit/subgraphs.log).

The correction in [final.cpp](Cover/diagnostics/final.cpp) is confined to
this supplementary search. The old search supplied incomplete hints
and is retained as [original-final.cpp](Cover/diagnostics/original-final.cpp).
The [offset reproduction](Cover/diagnostics/verify_offsets.py) matches
the final additional evidence. None of the external search programs is
invoked by the theorem.

For current theorem types and remaining goals see [HANDOFF.md](HANDOFF.md).
For build instructions see [README.md](README.md).
