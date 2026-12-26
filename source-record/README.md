# Source provenance

The read-only baseline is [u5n/maxdet-27-29 at a3f20f3](https://github.com/u5n/maxdet-27-29/tree/a3f20f3894d70b7e2d891f12c4db428635447a51).
The retrieved branch and recursive tree records are retained in
[branch-main.json](branch-main.json) and [git-tree.json](git-tree.json).
Running `python3 -B source-record/verify.py` from the project root
reconstructs the Git IDs of 84 blobs, every subtree and the root tree
`3f5ca22c5a0a57d9c80564fecaa67a272d074d48`. It also lists SHA-256
digests of the blobs. See [the local run](../research/logs/git-tree.log).

The large order-29 gzip input was obtained at the pinned commit and
verified against its Git object ID. The upstream
[restoration script](../supplements/restore.py) recovered the large
evidence file from the [v2.0.0 archive](https://github.com/u5n/maxdet-27-29/releases/download/v2.0.0/MaxDetLean.zip).
The archive and package digests are in [acquire.log](acquire.log).
Transient input downloads, the installed toolchain and rebuildable
Mathlib packages are excluded from the deliverable.

The Linux Lean 4.36.0 archive used in this run has SHA-256
`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.
The compiler reported commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The supplement manifest
pins each dependency. The top-level 4.37.1 arithmetic project is
retained as upstream material. It was outside this matrix build.

The new proof sources, generators, reports and logs are under
[research](../research). One separate adaptation of the original
Wide27 source reduces peak kernel memory demand. It changes the
proof structure while keeping the two declarations and inputs fixed.
The [diff](../research/adapted/Wide27.diff) and
[comparison](../research/adapted/verify.py) accompany it. The original Wide27 source is retained byte for byte.

## Release layout

The baseline tree contains 84 blobs. For paths changed in the third
edition, the offline verifier reads the archived copies in `v2/`.
It reads the other blobs in the live tree. Each blob must match the
recorded Git object ID. The live edition has separate checksums in
the root and in [the release manifest](../research/DELIVERY.sha256).

Four pairs of historical logs differed only in capitalization.
The capitalized names are unchanged. In `research/logs/round2/` the
lowercase logs `prefix.log`, `prune.log`, `subdivide.log` and `trim.log`
now carry the suffix `-lower.log` in place of `.log`. This preserves
both files in each pair on case-insensitive systems.

The [second generator evidence](../supplements/restore.py) can be
restored from MaxDetLean.zip. The release tree contains all formal
proof sources, the audit inputs and the archived build logs. Lean
build products and dependency caches are excluded.
