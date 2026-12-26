# Publication and verification guide

Haozun Huang · The Hadamard maximal determinant problem at orders 27 and 29 · Edition 2.0.0

[Edition DOI](https://doi.org/10.5281/zenodo.25535709) · [Concept DOI](https://doi.org/10.5281/zenodo.25514678) · [Original paper](https://doi.org/10.5281/zenodo.25514679) · [Tagged source](https://github.com/u5n/maxdet-27-29/tree/v2.0.0)

## Contents

| Release file | Use |
|---|---|
| `01-maxdet.pdf` | Read the paper. This is byte-identical to `paper/main.pdf`. |
| `02-maxdet-source.zip` | Open the PDF first or build `main.tex` with pdfLaTeX. The sign arrays are typeset from inline cells. |
| `03-maxdet-27-29.zip` | Reproduce the original computation and inspect the release metadata. |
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

The extremal values and the order-27 Gram classification are computer-assisted results. The new comparison tests every entry in each direction on the two previously generated lists. The formal supplements prove the stated intervals, their own coverage statements and selected exclusions. The final pairing conditions in the Lean reductions remain open.

**Statement by the submitting contributor**

> I understood the broad research problem and chose the overall direction of the work. OpenAI Codex wrote the manuscript and assisted with the mathematical arguments, algorithms, computations and Lean formalization. Multiple AI agents reviewed the work, and verification scripts checked the numerical results. I understood some parts of the work, but I did not personally verify the technical mathematical derivations. I take responsibility for this submission.

Only Haozun Huang is listed as the human contributor. The paper uses CC BY 4.0 and the software uses MIT.
