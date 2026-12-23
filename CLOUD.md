# Continuing the order 27 and 29 computations

[Paper on Hexagon](https://hexagonmath.org/abs/2612.06134) · [Zenodo edition 2.0.0](https://doi.org/10.5281/zenodo.25535709) · [Release files](https://github.com/u5n/maxdet-27-29/releases/tag/v2.0.0)

The main branch includes the source files from both published supplements. The [tagged edition](https://github.com/u5n/maxdet-27-29/tree/v2.0.0) is the archived paper and first computation. Its root checksums cover that edition. Each supplement has a separate manifest.

## Start from a fresh clone

Python 3.11 or later suffices for the initial checks. Keep Python assertions enabled. On Linux or Windows, run the following commands from the same shell.

```sh
git -c core.autocrlf=false clone https://github.com/u5n/maxdet-27-29.git
cd maxdet-27-29
python -B verify_release.py
python -B supplements/restore.py --download
python -B supplements/MaxDetLean/run.py
```

The first check verifies the paper sources, the recorded witnesses and the numerical bounds. The restore step downloads the public 2.0.0 archive, checks its SHA-256, and retrieves only `MaxDetLean/evidence.zip`. It validates both manifests and refuses to overwrite an existing file. The last command checks the second computation's recorded evidence and source files.

If you already have the release files, use this offline procedure from the repository root. Here `../v2` holds the six downloads, including `SHA256SUMS`.

```sh
python -B verify_release.py --require-zip --artifacts ../v2
python -B supplements/restore.py --archive ../v2/MaxDetLean.zip
python -B supplements/restore.py
```

To reconstruct the second lists and verify the permutation certificates in both directions, install NumPy in your Python environment and run `python -B supplements/MaxDetLean/run.py --maps`. For a fresh search, see the [full computation instructions](README.md#reproduce-the-calculations).

## Resume the formal proofs

| Project | Version | Entry point |
|---|---|---|
| Original arithmetic and column lemmas | Lean 4.37.1 | [Solution.lean](Solution.lean) |
| Second generator, certificates and reductions | Lean 4.36.0 with pinned Mathlib | [MaxDetLean](supplements/MaxDetLean/RESULT.md) |
| Coverage and remaining pair tests | Same Mathlib project | [Closure](supplements/Closure/RESULT.md) |

Use the environment in `supplements/MaxDetLean` for the two supplements. The [coverage proofs](supplements/Closure/Final.lean) use the formal enumeration. In [Vanishing.lean](supplements/Closure/Vanishing.lean), `Exact.Light.reduce27` requires checked pairs on `rest27`, and `Exact.Light.reduce29` requires a successful pair test on `jobs29 0`. An independent calculation of the permutation maps cannot discharge either premise. The two exact values in the paper use computer-assisted proofs.
