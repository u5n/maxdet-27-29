# Changes relative to the pinned Git tree

The reference is [a3f20f3](../source-record/README.md). The 84
tracked files agree with their saved Git object IDs. None was
deleted or replaced. The only additional file inside the original
supplement directories is the restored release input
`supplements/MaxDetLean/evidence.zip`. Its digest is checked
by the upstream verification scripts.

The research build uses [an alternate copy](adapted/Closure/Wide27.lean)
for one upstream module. The [diff](adapted/Wide27.diff) changes
the proof structure for the two costly entries. The
[comparison](adapted/verify.py) checks the literal inputs and
both theorem declarations. In the counts below this still
constitutes one upstream module.

## Modules

The total of 945 local matrix modules comprises 913 new modules
plus the 32 original module names. This count excludes audit
entry points and top-level historical files. Every listed module
was compiled. The last column counts separately logged kernel
replays with a recorded source hash matching the delivered file.
The [underlying index](logs/replay-index.log) is reproducible with
`python3 -B research/audit/replays.py`. It deliberately leaves out
upstream replay logs that lack such hashes.

| Module family | Compiled | Indexed replays |
|---|---:|---:|
| Archive27 | 124 | 68 |
| Archive29 | 57 | 50 |
| Catalogue29 | 6 | 6 |
| Closure | 22 | 0 |
| Direct | 42 | 42 |
| Energy | 1 | 1 |
| Exact | 10 | 0 |
| Joint | 4 | 4 |
| Order27 | 219 | 219 |
| Order29 | 15 | 15 |
| Overlap | 9 | 9 |
| Panel25 | 22 | 22 |
| Panel26 | 59 | 24 |
| Pivot | 57 | 2 |
| Six29 | 78 | 11 |
| Slices | 28 | 28 |
| Tetra | 6 | 6 |
| Trine | 2 | 2 |
| Types29 | 40 | 1 |
| Upper29 | 144 | 144 |
| Total | 945 | 654 |

## Other additions

* [00-READ-ME-ZH](../00-READ-ME-ZH.md) and
  [HANDOFF](HANDOFF.md) state the main results and gaps. The
  [timeline](STATUS.md) preserves intermediate statuses.
* [Source records](../source-record/README.md) retain baseline
  metadata and hashes. The [literature notes](literature/AUDIT_zh.md)
  document the date and scope of prior-work searches.
* [Scripts and build entry points](README.md) include the audit,
  regeneration, independent replay, offline log comparison and
  packaging commands. Inputs, exact certificates and evidence for
  particular claims sit inside their subject directories.
* External work includes the [27th-order deeper layers](Order27/deeper/README.md),
  [induced paths](Order27/deeper/COGRAPHS.md),
  [order-29 generation comparison](pilot/README.md),
  [fixed-Gram census](Archive29/Census/README.md),
  [low-rank calculation](Tetra/README.md) and
  [one-sided majority test](Joint/Majority/README.md).
  The individual reports distinguish ordinary computer-assisted
  proofs from theorems checked in Lean.
* [DELIVERY.sha256](DELIVERY.sha256) lists every source, historical
  input, supplement and retained log in this ZIP except the manifest
  itself. Comparing its paths with the 84 paths in
  [git-tree.json](../source-record/git-tree.json) gives a file-level
  inventory of the additions.

No Git history, access credentials, downloaded toolchain, package
cache or precompiled matrix objects are required in this ZIP.
