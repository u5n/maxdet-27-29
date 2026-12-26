# Publication and verification guide

Haozun Huang · The Hadamard maximal determinant problem at orders 27 and 29 · Edition 3.0.0

[Edition DOI](https://doi.org/10.5281/zenodo.25661548) · [Concept DOI](https://doi.org/10.5281/zenodo.25514678) · [Original paper](https://doi.org/10.5281/zenodo.25514679) · [Tagged source](https://github.com/u5n/maxdet-27-29/tree/v3.0.0)

## Contents

| Release file | Use |
|---|---|
| `01-maxdet.pdf` | Read the paper. This is byte-identical to `paper/main.pdf`. |
| `02-maxdet-source.zip` | Open the PDF first or build `main.tex` with pdfLaTeX. The sign arrays are typeset from inline cells. |
| `03-maxdet-27-29.zip` | Full release tree, including the paper, both computations, formal proofs and audit records. Restore the archived evidence separately as described below. |
| `MaxDetLean.zip` | Extract the frozen base project, second generator and permutation evidence. |
| `Closure.zip` | Extract the frozen formal supplement next to `MaxDetLean/`. |
| `SHA256SUMS` | Check the five binary downloads. The file of the same name in the repository covers the checked-out files. |

The paper source for Hexagon consists solely of `paper/main.tex`. The embedded figure uses the signs from `witness.txt`. The other materials are distributed through the DOI and GitHub release. The root files `maxdet.tex` and `01-maxdet.pdf` preserve the original paths.

## Reproduction

Save the PDF, four ZIPs and checksum file together. Extract `03-maxdet-27-29.zip`. In the resulting `maxdet-27-29` directory, run

```sh
python -B verify_release.py --require-zip --artifacts ..
```

For checking a checkout without the downloads, use `python -B verify_release.py`. These commands run the arithmetic and witness checks, compare file digests, check the inline witnesses against the input, and validate the citation anchors. They invoke no Lean process. The [reproduction instructions](README.md) distinguish the independent generation from the permutation-map comparison.

To compile the paper, copy `paper/main.tex` to a clean directory and run `pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex` three times. Cross-references are internal. The PDF bytes can depend on the TeX distribution and build timestamp.

## Scope and attribution

Theorem B has a complete Lean proof, including attainment and the bound for arbitrary order-29 sign matrices. Theorem A uses computer-assisted coverage. The Lean results at order 27 certify attainment, an upper bound and a classification within the archived list. The [remaining work](research/Global27/Ladder.lean) includes coverage beyond the 184 labelled prefixes for strict improvement.

Use the following commands from the extracted source tree. The second generator's evidence is bundled in the unchanged MaxDetLean archive. The matrix project uses Lean 4.36.0. The full order-29 command requires network access to the pinned dependencies on a fresh system.

~~~sh
python3 -B supplements/restore.py --archive ../MaxDetLean.zip
python3 -B research/audit/check_zip.py ../03-maxdet-27-29.zip
bash research/verify29.sh
~~~

[Source history](source-record/README.md) documents how the repository preserves the earlier tree. The archived checks distinguish ordinary compilation, theorem type checks, dependency traversal and the additional kernel replays of selected modules.

**Statement by the submitting contributor**

> I understood the broad research problem and chose the overall direction of the work. OpenAI Codex wrote the manuscript and assisted with the mathematical arguments, algorithms, computations and Lean formalization. Multiple AI agents reviewed the work, and verification scripts checked the numerical results. I understood some parts of the work, but I did not personally verify the technical mathematical derivations. I take responsibility for this submission.

Only Haozun Huang is listed as the human contributor. The paper uses CC BY 4.0 and the software uses MIT.
