# Continuing the order 27 and 29 computations

[Earlier paper on Hexagon](https://hexagonmath.org/abs/2612.06134) · [Zenodo edition 3.0.0](https://doi.org/10.5281/zenodo.25661548) · [Release files](https://github.com/u5n/maxdet-27-29/releases/tag/v3.0.0)

The main branch includes the sources of both published supplements and the new formalization. The [tagged edition](https://github.com/u5n/maxdet-27-29/tree/v3.0.0) includes the paper, both computations and the additional Lean proofs. Each supplement has a separate manifest.

## Start from a fresh clone

Python 3.11 or later suffices for the initial checks. Keep Python assertions enabled. On Linux or Windows, run the following commands from the same shell.

```sh
git -c core.autocrlf=false clone https://github.com/u5n/maxdet-27-29.git
cd maxdet-27-29
python -B verify_release.py
python -B supplements/restore.py --download
python -B supplements/MaxDetLean/run.py
```

The first check verifies the paper sources, the recorded witnesses and the numerical bounds. The restore step downloads the frozen 2.0.0 archive, checks its SHA-256, and retrieves only `MaxDetLean/evidence.zip`. It validates both manifests and refuses to overwrite an existing file. The last command checks the second computation's recorded evidence and source files.

If you already have the release files, use this offline procedure from the repository root. Here `../v3` holds the six downloads, including `SHA256SUMS`.

```sh
python -B verify_release.py --require-zip --artifacts ../v3
python -B supplements/restore.py --archive ../v3/MaxDetLean.zip
python -B supplements/restore.py
```

To reconstruct the second lists and verify the permutation certificates in both directions, install NumPy in your Python environment and run `python -B supplements/MaxDetLean/run.py --maps`. For a fresh search, see the [full computation instructions](README.md#reproduce-the-calculations).

## Resume the formal proofs

| Project | Version | Entry point |
|---|---|---|
| Original arithmetic and column lemmas | Lean 4.37.1 | [Solution.lean](Solution.lean) |
| Second generator, certificates and reductions | Lean 4.36.0 with pinned Mathlib | [MaxDetLean](supplements/MaxDetLean/RESULT.md) |
| Coverage and remaining pair tests | Same Mathlib project | [Closure](supplements/Closure/RESULT.md) |
| Global order-29 theorem | Lean 4.36.0 with pinned Mathlib | [Conclusion](research/Cover/Conclusion.lean) |
| Order-27 coverage work | Same matrix project | [Next steps](research/Global27/README.md) |

Run from the project root with Bash, Python 3.11+ and elan.

~~~sh
python3 -B source-record/verify.py
python3 -B research/audit/check_zip.py
bash research/verify29.sh
~~~

The command for order 29 builds the dependencies of the final theorem, then runs the matrix statement check and the separate dependency traversal. The earlier pair reductions retain their hypotheses. The new order-29 proof uses a different coverage argument. The joint full-project check leaves order 27 open. See the [build guide](research/README.md) for the difference between a full import and a separate kernel replay.
