# Order 27 activity record

All times are UTC. This log concerns only the order-27 mathematical development and initial Lean toolchain setup assigned to this contributor. The separate archive group has its own records. Work on the two streams overlapped. These are elapsed wall-clock times and cannot be added as CPU time.

| Work | Started | Finished |
|---|---|---|
| Lean 4.36.0 toolchain setup | 2026-12-25 18:00:09 | 2026-12-25 18:03:29 |
| Order 27 research and handoff | 2026-12-25 18:02:34 | 2026-12-26 00:36:00 |
| Strict compilation of `Order27.Residual` | 2026-12-25 23:17:44 | 2026-12-25 23:53:06 |
| Strict compilation of `Order27.Frontier` | 2026-12-26 00:14:31 | 2026-12-26 00:19:42 |

The [build log](logs/build.log) records strict compilation of 219 source modules. Compilation used Lean 4.36.0, one worker per invocation and warnings as errors. The final [signature and axiom output](logs/axioms.log) has 78 checks in `Residual` and four in `Frontier`. The [metadata check](logs/exported.log) found the same dependencies for these 82 names across 4,955 exported records. Eight private helper constants have no separate export record. The implication `optimal_if_empty` has one premise and does not count as a closed proof of optimality.

## Second kernel replay

The following groups are disjoint and cover all 219 modules. Each group's source hashes were compared with the published sources and the strict compilation log. This replay uses the same pinned Lean kernel on the compiled declarations through [the grouped replay harness](../replay_batch.py), with an independent initial environment for each group. It does not constitute validation by a second proof assistant. The entries column counts records reported by the replay harness, which include non-theorem declarations and differ from the compiler's axiom-table records.

| Group | Started | Finished | Modules | Entries |
|---|---|---|---:|---:|
| [A](logs/replay/A.log) | 2026-12-25 21:03:52 | 2026-12-25 21:05:06 | 35 | 799 |
| [B](logs/replay/B.log) | 2026-12-25 21:11:23 | 2026-12-25 21:23:11 | 18 | 330 |
| [C](logs/replay/C.log) | 2026-12-25 21:23:11 | 2026-12-25 21:29:59 | 45 | 868 |
| [D](logs/replay/D.log) | 2026-12-25 21:29:59 | 2026-12-25 21:58:33 | 33 | 463 |
| [E](logs/replay/E.log) | 2026-12-25 23:53:13 | 2026-12-26 00:09:52 | 87 | 2494 |
| [F](logs/replay/F.log) | 2026-12-26 00:19:43 | 2026-12-26 00:21:21 | 1 | 9 |
| Total | | | 219 | 4963 |

## External calculations

The first check regenerates data used by the formalized proofs. The remaining checks cover mathematical arguments or terminal data outside Lean. None adds a hypothesis or an axiom to the compiled project.

| Check | Started | Finished |
|---|---|---|
| [Generator round trip over 95 files](logs/verify.log) | 2026-12-25 23:36:40 | 2026-12-25 23:37:11 |
| [Inverse forms and regularity](logs/regular-check.log) | 2026-12-25 23:46:52 | 2026-12-25 23:46:55 |
| [Deeper deletion layers and square coverage](deeper/check.log) | 2026-12-26 00:17:47 | 2026-12-26 00:23:48 |
| [P4-free graphs](deeper/cograph-check.log) | 2026-12-26 00:31:25 | 2026-12-26 00:33:17 |
| [Regeneration of all deletion triangles](deeper/triangles-check.log) | 2026-12-26 00:31:56 | 2026-12-26 00:35:51 |
| [Independent review of terminal matrices](deeper/review.log) | 2026-12-26 00:34:10 | 2026-12-26 00:34:34 |

The reported times are the recorded runs associated with the delivered versions. Earlier exploratory calculations and unsuccessful compiler attempts are excluded from these individual rows. No token accounting was available.
