# The Hadamard maximal determinant problem at orders 27 and 29

**Haozun Huang** · [Paper](paper/main.pdf) · [Self-contained TeX](paper/main.tex) · [Version DOI](https://doi.org/10.5281/zenodo.25661548) · [Code and certificates](https://github.com/u5n/maxdet-27-29/releases/tag/v3.0.0)

For a square matrix of signs, let $g(n)=\max |\det X|/2^{n-1}$. Sections 2–6 give the computer-assisted arguments for both orders. Section 7 describes a Lean proof of the order-29 maximum and the scope of the order-27 formalization.

**Order 29 in Lean 4.36.0** · [Final theorem](research/Cover/Conclusion.lean) · [Direct matrix statement](research/audit/Order29.lean) · [Hypothesis audit](research/logs/round2/audit/order29.log) · [Build instructions](research/README.md) · [中文说明](00-READ-ME-ZH.md)

| Cite | Input and scope | Conclusion | Where to check |
|---|---|---|---|
| Theorem A | All order-27 sign matrices, including equality | $g(27)=546\cdot6^{11}=198087192576$. Both normalized Grams of an extremizer have blocks of sizes 6, 7, 7, 7. | [Generator](tree.cpp), [column tests](columns.cpp), [witness](witness.txt) |
| Theorem B | All order-29 sign matrices, strict search above the witness | $g(29)=320\cdot7^{12}=4429211904320$. The theorem determines the value only. | [Global Lean proof](research/Cover/Conclusion.lean), [generator](order29.cpp), [two-sided check](replay.cpp), [witness](witness.txt) |
| Corollary 1.1 | Theorem B, with $m=7$ in $4m+1$ | $v_7(g(29))=12<13$, contradicting the divisibility pattern discussed by [Brent et al., §7.1](https://arxiv.org/abs/1112.4160). | [Exact arithmetic](verify.py) |
| Proposition 2.2 | Positive definite integral symmetric order-27 Gram candidate, diagonal 27, off-diagonal entries congruent to 3 modulo 4 and determinant at least the witness Gram determinant | At most two exceptional pairs, each of value $-5$ or $7$. | [Arithmetic lemmas](Solution.lean), [numerical checks](verify.py) |
| Lemma 3.2 and Proposition 4.1 | Within-class profile permutations at order 29, and a list covering both Grams at the cut | Integer loss identity and a necessary test of simultaneous column moments. | [Formal statements](Challenge.lean), [proofs](Solution.lean) |

## Cite this edition

```bibtex
@misc{Huang2026Hadamard2729,
  author = {Huang, Haozun},
  title = {The {Hadamard} maximal determinant problem at orders 27 and 29},
  year = {2026},
  version = {3.0.0},
  publisher = {Zenodo},
  doi = {10.5281/zenodo.25661548},
  url = {https://doi.org/10.5281/zenodo.25661548}
}
```

The [initial edition](https://doi.org/10.5281/zenodo.25514679) and its [source commit](https://github.com/u5n/maxdet-27-29/tree/210bc51a019d164642df2d69e860b082e0dae27e) remain available. The [concept DOI](https://doi.org/10.5281/zenodo.25514678) follows all editions. The [second edition](https://doi.org/10.5281/zenodo.25535709) added a second generator and permutation certificates in both directions. The current edition retains both extremal values and adds a formal proof of Theorem B.

## Two enumerations

Each row of an original decompressed list contains $k^2$ followed by the strict lower triangle in row order. Here $k=|\det X|/2^{n-1}$ and the diagonal equals the order. Each generator retains complete arrays. Distinct arrays can represent the same permutation class.

| Order | Cut | First list | Second list | Maps in both directions | Survivors in either list |
|---|---|---:|---:|---:|---:|
| 27 | $k\ge 198087192576$ | 3,868 | 3,887 | 7,755 | 1 |
| 29 | $k>4429211904320$ | 1,062,989 | 1,095,969 | 2,158,958 | 0 |

On the second list at order 27, row 3882 maps to row 2761 of the first list, with zero-based indexing. The two enumerations use the same mathematical reductions. Their implementations choose different representatives. The maps compare every off-diagonal position and establish equality of the two sets of permutation classes. Section 3 supplies the coverage argument. The two-sided test requires the entire candidate list at a given cut, including self-pairs.

## Reproduce the calculations

Use a byte-preserving checkout with Python 3.11 or later and assertions enabled. On Windows, set `core.autocrlf=false` when cloning. The default command verifies the manifest, exact witness determinants, numerical inequalities and partition extrema. No Lean toolchain is needed for the commands below.

```sh
python -B verify.py
python -B verify.py --jobs 8 --leaves
python -B verify.py --jobs 8 --independent
python -B verify.py --jobs 8 --full
```

- `--leaves` recomputes all leading minors, determinants and Hasse tests and runs the original column checker.
- `--independent` uses the separate column checker with modular inversion followed by exact matrix multiplication.
- `--full` regenerates the first lists from a single point, checks the reference digests and runs the terminal tests.
- The native programs use C++20, 128-bit integers, OpenMP and GMP. The driver uses `g++` or the executable in `CXX`.

For the second generator, extract [MaxDetLean.zip](https://github.com/u5n/maxdet-27-29/releases/download/v3.0.0/MaxDetLean.zip) and [Closure.zip](https://github.com/u5n/maxdet-27-29/releases/download/v3.0.0/Closure.zip) side by side. Inside `MaxDetLean` run `python -B run.py --maps` to reconstruct the second lists from the certificates and compare the triangles. This step requires NumPy. Use `python -B run.py --full --jobs 8` for a fresh enumeration, which additionally requires the native dependencies and zlib. Use the embedded reference inputs so that the original checksums apply. The detailed reports preserved inside the supplements describe the state of the proof at their respective dates.

## Formal verification

[Exact.Optimal](supplements/MaxDetLean/Exact/Basics.lean) includes both an attaining matrix and an upper bound for every sign matrix of the given order. The matrix project uses Lean 4.36.0 and a [pinned Mathlib](supplements/MaxDetLean/lake-manifest.json).

| Order | Lean result | Scope |
|---|---|---|
| 29 | `Upper29.Cover.Ends.Fast.optimal` proves `Exact.Optimal 29 1188957517256767569920` | All sign matrices. The proof determines the maximum. Classification of all equality cases remains open here. |
| 27 | 198,087,192,576 ≤ g(27) ≤ 203,133,168,717 | The [archive classification](research/Archive27/Main.lean) leaves entry 2761 among 3,868 indexed candidates. The [strict improvement reduction](research/Global27/Ladder.lean) still has a coverage premise. The exact value and the equality classification use the computer-assisted argument. |

The [order-29 argument](research/Cover/README.md) chooses one orientation and covers two extensions of a principal block of order 27. The [registered tasks](research/Cover/Decks.lean) have 902,366 initial addresses across 5,849 tasks. The [final count](research/Cover/Reports.lean) is zero. The [declaration traversal](research/audit/Uncached29.lean) records only `propext`, `Classical.choice` and `Quot.sound` in the [audit output](research/logs/round2/audit/uncached-stats.log). The logs cover 9,647 local modules across both orders. The import closure of the order-29 result comprises 8,335 local modules.

From the repository root, the first command checks the source hashes and witnesses with Python. The second command requires Bash, elan and access to the locked dependencies. It builds the order-29 proof and runs both standalone audits. Allow substantial time and space for the large certificates.

```sh
python3 -B research/audit/check_zip.py
bash research/verify29.sh
```

See [CLOUD.md](CLOUD.md) for the offline restoration of the second generator's evidence and [the order-27 notes](research/Global27/README.md) for the remaining proof obligations. The [original arithmetic project](formalization.yaml) uses Lean 4.37.1. Its four historical targets and the original conditional pair reductions are separate from the new order-29 proof.

## Sources and responsibility

Tamura and Solomon supplied the two lower bounds. See Brent's collections for [27](https://maths-people.anu.edu.au/~brent/maxdet/order27/) and [29](https://maths-people.anu.edu.au/~brent/maxdet/order29/), [Orrick et al.](https://arxiv.org/abs/math/0304410), the [pinned order-29 array](https://github.com/mizopl/hadamard-maxdet/blob/4f1c7b55b558a1091c2480616ab59ceb5ced465c/matrices/literature_witnesses/n029.txt), and [Uyar's order-23 method](https://doi.org/10.5281/zenodo.25122096).

**Contributor statement by Haozun Huang**

> I understood the broad research problem and chose the overall direction of the work. OpenAI Codex wrote the manuscript and assisted with the mathematical arguments, algorithms, computations and Lean formalization. Multiple AI agents reviewed the work, and verification scripts checked the numerical results. I understood some parts of the work, but I did not personally verify the technical mathematical derivations. I take responsibility for this submission.

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The project software is under the [MIT license](LICENSE). Source attributions for earlier constructions remain with their authors.

[Release instructions and checksums](SUBMISSION_PACK.md)

<details>
<summary>Generation transcript and control checks</summary>

The two complete generator logs below were reproduced line for line on 22 December 2026. The second run used 19 workers. It started at 05:15:36 UTC and completed at 05:44:00 UTC including controls, leaf checks, compilation and an earlier Lean arithmetic build. The search and first column programs here have the same code as that run. The packaged driver also includes the second column checker, inline digests, an optional illustration generator and the expanded Lean project.

In the output, `calls` counts recursive visits to the profile generator, `above` counts completed single extensions past the threshold, and `maximal` counts those passing the deletion test. At the last growth step `square` counts emissions before duplicate removal. `unique` counts distinct stored arrays within the step or batch. `pairs` counts profile pairs visited by the order-29 join. `DONE` counts the final merged arrays.

```text
n 27 strict 198087192575 excLimit 2
size calls above maximal square unique
2 1 3 3 0 3
3 12 12 5 0 4
4 36 30 14 0 10
5 172 111 26 0 14
6 412 220 59 0 29
7 1337 576 118 0 50
8 3435 1390 303 0 109
9 11199 4001 643 0 217
10 32245 10217 1428 0 431
11 91604 25645 3145 0 890
12 268342 67160 6965 0 1996
13 837059 185337 15802 0 4502
14 2570694 500174 35477 0 10217
15 7820353 1332118 80208 0 23464
16 23834731 3519953 177685 0 53905
17 71513319 9024397 380384 0 121118
18 206570252 21914816 775665 0 263607
19 567737158 48842214 1443960 0 539595
20 1430384126 95612040 2272497 0 973802
21 3044926509 152638211 3017081 0 1437762
22 4960716121 187410536 3590577 0 1825564
23 6454699897 200492192 4389235 0 2355670
batch 0 / 2355670
24 437023433 7146948 167541 0 55414
25 276027218 3311175 86271 0 28137
27 184630300 2109996 188775 502 17
batch 100000 / 2355670
24 471352854 6325656 53109 0 30391
25 164240315 1381440 10239 0 4798
27 32766953 215043 7824 0 0
batch 200000 / 2355670
24 379072603 9772943 308718 0 167863
25 767227397 14145934 494109 0 250590
27 1597522425 28464715 2834336 1375 86
batch 300000 / 2355670
24 324598447 11934759 688141 0 321561
25 1264579673 40084136 2741859 0 1319515
27 8126346499 329889898 66931526 4272 569
batch 400000 / 2355670
24 317048520 11539338 465638 0 234943
25 892629390 26312686 915404 0 559513
27 3077727599 86955720 8105521 80 20
batch 500000 / 2355670
24 364825132 9488317 134576 0 95125
25 409057162 7327577 72666 0 51839
27 291054999 3698966 70116 0 0
batch 600000 / 2355670
24 364902329 9799309 209937 0 139421
25 562295390 12895601 241340 0 169564
27 901745078 18157264 813309 0 0
batch 700000 / 2355670
24 376744678 9733396 196819 0 126943
25 551297357 11508973 249465 0 165069
27 942939762 19129568 1144271 3 2
batch 800000 / 2355670
24 379008283 10693008 257291 0 146795
25 673742760 13359137 355264 0 208939
27 1320839934 25346424 2258733 7 4
batch 900000 / 2355670
24 301727527 13019832 535499 0 311387
25 1271833436 36275061 1443464 0 826417
27 5166218791 138069035 19730553 1209 154
batch 1000000 / 2355670
24 245347183 14027845 868271 0 529164
25 1661012740 81389089 5756528 0 3503315
27 19267150995 1072868940 229492562 7006 1809
batch 1100000 / 2355670
24 288086305 11913173 294273 0 179420
25 601206853 21366447 717145 0 403905
27 1861597144 90098978 13558743 1052 179
batch 1200000 / 2355670
24 319565733 11336424 232810 0 146339
25 553224458 15300826 294537 0 205532
27 1078418116 26505246 1569568 0 0
batch 1300000 / 2355670
24 322485835 11450139 219546 0 137747
25 535287332 14364094 300904 0 202758
27 1105446854 30199928 2580841 10 4
batch 1400000 / 2355670
24 301453722 13058665 520877 0 276573
25 1018064630 36150875 1770448 0 990798
27 5921772145 232853983 39970398 755 151
batch 1500000 / 2355670
24 214012759 13203073 660648 0 386727
25 1028594523 57228372 3580628 0 2213399
27 10300851985 673465637 128482271 2959 1019
batch 1600000 / 2355670
24 256842420 12258351 297689 0 172170
25 560809550 20143185 543775 0 338672
27 1644524827 60239886 6271200 29 10
batch 1700000 / 2355670
24 230374992 12139646 521713 0 277395
25 699626239 35407247 1367353 0 844025
27 3016422961 154778578 13498224 131 59
batch 1800000 / 2355670
24 377086560 8352388 114507 0 59682
25 168810601 6244630 122085 0 77716
27 248794422 10514038 492383 1 1
batch 1900000 / 2355670
24 384017749 8767003 74910 0 45052
25 202649909 2978237 16044 0 10586
27 60696202 559221 4927 0 0
batch 2000000 / 2355670
24 402148971 8688267 101477 0 56509
25 238212472 4427299 44049 0 27057
27 148426949 1999143 39609 0 0
batch 2100000 / 2355670
24 428623072 8306201 102383 0 53386
25 231803424 4199722 51124 0 28904
27 155250940 2448159 71157 0 0
batch 2200000 / 2355670
24 439993771 8403387 122511 0 66673
25 317964767 5151572 82162 0 47481
27 281184188 4121334 152158 0 0
batch 2300000 / 2355670
24 256049516 4401107 88608 0 43381
25 218431608 3254089 76904 0 39541
27 251322378 3440751 151128 0 0
DONE 3868
n 29 strict 4429211904320 all digits
size calls above maximal square unique pairs
2 1 2 2 0 2 0
3 6 6 3 0 3 0
4 19 13 7 0 6 0
5 64 33 4 0 4 0
6 61 16 4 0 4 0
7 78 19 4 0 4 0
8 98 20 5 0 5 0
9 152 29 5 0 5 0
10 175 30 6 0 6 0
11 254 41 6 0 6 0
12 284 42 7 0 7 0
13 412 55 7 0 7 0
14 462 56 8 0 8 0
15 640 71 8 0 8 0
16 725 72 9 0 9 0
17 985 89 9 0 9 0
18 1110 92 12 0 12 0
19 1692 134 19 0 18 0
20 2590 245 43 0 33 0
21 5451 651 86 0 61 0
22 11990 1813 192 0 126 0
23 33121 5393 450 0 262 0
24 95346 15839 1229 0 645 0
25 329356 58668 6382 0 2772 0
26 2243520 480797 63969 0 26230 0
batch 0 / 26230
27 5172397 774435 150822 0 18624 0
29 345601543 84001984 58577344 1044972 237 1800792227
batch 2000 / 26230
27 4406501 899121 133574 0 35403 0
29 379145964 90490454 39683688 9068 320 636178196
batch 4000 / 26230
27 3822469 852171 115094 0 36916 0
29 365266268 100595791 49338301 158182 749 914001575
batch 6000 / 26230
27 3571648 870221 122996 0 44005 0
29 481129517 141829684 67192538 57401 2520 1883474860
batch 8000 / 26230
27 2907144 706431 69919 0 36005 0
29 277950770 76035076 27325916 3419 779 420674667
batch 10000 / 26230
27 3171818 839232 125416 0 49516 0
29 556868599 186062703 90800708 73052 6335 3099591114
batch 12000 / 26230
27 2613823 685707 72572 0 38084 0
29 325069353 106324731 47686523 25819 5542 1671052751
batch 14000 / 26230
27 2801531 793921 117428 0 55913 0
29 588461222 214571691 104348972 93391 23193 6641928329
batch 16000 / 26230
27 2458829 708274 93187 0 54968 0
29 504279619 186037998 85011272 70351 25805 4493490477
batch 18000 / 26230
27 2411116 745939 114664 0 65150 0
29 602994376 238295258 109605850 169784 55358 5874241407
batch 20000 / 26230
27 2248991 739930 125194 0 78833 0
29 710159316 300514011 142552405 302886 120532 9773446716
batch 22000 / 26230
27 1866987 681081 144065 0 99019 0
29 808632468 396891467 199768070 1401089 827919 13478602682
batch 24000 / 26230
27 2259221 668874 66841 0 39832 0
29 254209879 94781148 31333432 54104 22928 1047133394
batch 26000 / 26230
27 420231 93873 8922 0 3113 0
29 17981721 4219888 904142 1232 10 5065271
DONE 1062989
maximum normalized 27-minor 453523602351432281731804 record hits 1
maximum normalized 27-minor 453523602351432281731804 record hits 1
two positive order-29 controls recovered
independent Bareiss and Hasse 27 {'ok': 3868}
columns 27 single {'span': 2638, 'norm': 1228, 'live': 1, 'orth': 1}
columns 27 dual {'moment': 2287, 'norm': 1192}
independent Bareiss and Hasse 29 {'ok': 1062989}
columns 29 dual {'moment': 533436, 'norm': 529553}
```

</details>
