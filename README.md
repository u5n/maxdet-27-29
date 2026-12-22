# The Hadamard maximal determinant problem at orders 27 and 29

**Haozun Huang** • [Preprint, version 1](01-maxdet.pdf) • [TeX source](maxdet.tex) • [Proof interface](Challenge.lean) • [Verification script](verify.py)

This is a computer-assisted proof submitted for independent scrutiny. For an order-`n` sign matrix write `k = |det X| / 2^(n-1)`. The paper argues that the maxima are the values attained by the existing constructions.

| Order | Maximum k claimed | Maximum absolute determinant claimed | Scope |
|---|---:|---:|---|
| 27 | 198,087,192,576 | 13,293,406,466,724,593,664 | Includes equality. Both normalized Grams have the four block sizes 6, 7, 7, 7 up to permutation. |
| 29 | 4,429,211,904,320 | 1,188,957,517,256,767,569,920 | Strictly larger values are excluded. The equality cases have not been classified. |

The value at order 29 would disprove the general divisibility pattern discussed by [Brent et al., §7.1](https://arxiv.org/abs/1112.4160). The 7-adic valuation is 12, one less than required. The computation does not depend on the optimality of any order-23 construction.

## Reproduce the computation

Use a byte-preserving checkout. On Windows, set `git -c core.autocrlf=false clone https://github.com/u5n/maxdet-27-29.git` or extract the release ZIP. The checksum manifest covers all tracked files except itself.

```sh
python -B verify.py
python -B verify.py --jobs 8 --leaves
python -B verify.py --jobs 8 --independent
python -B verify.py --jobs 8 --full
python -B verify.py --lean
```

- The first command uses only Python 3.11+ and checks the witnesses, numerical inequalities, block extrema and checksums. Do not disable assertions.
- `--leaves` decompresses both archives, checks every leading principal minor by unbounded-integer Bareiss elimination and checks the Hasse invariants at 2 and at all odd prime factors of the determinant. At all other odd primes unimodularity suffices. It then reruns the column tests.
- `--independent` runs [a second column implementation](replay.cpp) with modular inversion, exact multiplication checks, mixed-radix sign counts and a sorted lookup of opposite Gram matrices. It checks the certificates at the leaves. The generators are not called.
- `--full` rebuilds both searches from one vertex, normalizes line endings to LF, compares the exact digests and performs the terminal checks. It includes the controls in `--small`. Add `--independent` to check the newly generated files with both column implementations. All programs build in a temporary directory. Allow several GB of free RAM and temporary storage.
- `--lean` uses the pinned Lean 4.37.1 toolchain and the standard library, builds with warnings as errors and replays the three modules with `leanchecker`.
- `--small` runs controls, including the two order-29 witness paths, a high order-23 cut, and five finite stability checks. `--search` is an optional heuristic experiment. Neither is an input to the upper bounds.

The native programs require a C++20 compiler with 128-bit integers and OpenMP. Install GMP with its headers for the generators and main column checker. The script uses `g++` or the executable in `CXX`. The reference environment was Windows x64, Python 3.13.18 and MSYS2 UCRT64 GCC 16.2.0. The exact counts below are for this implementation. Distinct stored triangles may be isomorphic. An unexpected hash is a failed replay and should be investigated.

## What to audit

1. Section 2 limits the exceptional off-diagonal entries for order 27. The code [tree.cpp](tree.cpp) allows two exceptional pairs, including pairs that meet. At order 29 [order29.cpp](order29.cpp) accepts all fourteen possible off-diagonal entries. The latter test permits every integer rearrangement loss between zero and the reversed-order maximum before restoring actual placements.
2. [minor.hpp](minor.hpp) implements exact quotients for known integral minor identities. The bounds and modular lifting argument are in Section 6.1. The two generators retain whole triangles for equality checks.
3. Each row of a decompressed list holds the normalized Gram determinant followed by the strict lower triangle, in row order. The diagonal entries are the order. [columns.cpp](columns.cpp) indexes the whole archive before checking the opposite Gram. Do not apply the two-sided test to an arbitrary subset.
4. A full independent reimplementation of the generator, especially the relative-permutation search, would give further evidence. The auxiliary column verifier does not establish coverage.

| Cut | Stored | Distinct roots | No column | Other exclusions | Survive |
|---|---:|---:|---:|---:|---:|
| 27, record included | 3,868 | 1,014 | 1,228 | 2,638 span and 1 partner | 1 |
| 27, above record | 3,479 | 1,013 | 1,192 | 2,287 opposite moments | 0 |
| 29, above record | 1,062,989 | 26,281 | 529,553 | 533,436 opposite moments | 0 |

## Lean statements

The [formalization metadata](formalization.yaml) selects four closed theorems. The [Solution](Solution.lean) also checks the order-27 witness distances, partition recursion, several numerical inequalities and other supporting facts. Both the review interface and Solution contain checked proofs with no placeholders.

| Declaration in MaxDet | Meaning |
|---|---|
| `columnMoments` | For a sign matrix X and a symmetric scaled left inverse K of its row Gram, a single sign vector at each index realizes both its required quadratic norm and every diagonal moment of the opposite Gram. The traces agree as well. |
| `twoProfiles` | The two final profiles force a lower threshold on the larger profile and on the core. |
| `propagate` | An inequality for the chosen next principal minor propagates a necessary inequality to its parent. |
| `jointLoss` | The two determinant identities and the mixed-minor shift imply the integral quadratic used to pretest relative placements. |

Matrix indices in the Lean statements are natural numbers restricted to the initial `n` positions for all sums and sign predicates. The array K can be extended by zero outside this range. `powP n A r` denotes the power with exponent `r+1`. The formal results do not prove Theorems A and B end to end. In particular, the matrix reductions, local quadratic form arguments, full tree coverage and execution of the finite tests remain external. There has been no independent human peer review.

For a sandboxed Comparator run on a supported Linux system use `lake comparator --config comparator.json` after building. The GitHub Actions workflow is a manual mechanical preflight. A successful preflight does not confer a registry entry.

## Paper and provenance

To redraw Figure 1, install ReportLab and run `python -B -c "import verify; verify.witness_figure()"` from this directory. This creates `signs.pdf`. Compile `maxdet.tex` with Tectonic 0.17.0 or another compatible TeX system. The preprint uses the convention that a filled cell is negative. The [witness file](witness.txt) uses literal signs.

The paired principal-minor method and one-sided column tests adapt ideas from [Uyar's order-23 preprint](https://doi.org/10.5281/zenodo.25122096). For the order-27 construction see [Brent's collection](https://maths-people.anu.edu.au/~brent/maxdet/order27/). The [construction catalogue](https://github.com/mizopl/hadamard-maxdet/tree/main/matrices/literature_witnesses) supplies the order-23 and order-29 witness data. See [Orrick, Solomon, Dowdeswell and Smith](https://arxiv.org/abs/math/0304410) for those records.

Haozun Huang specified the research questions, thresholds, search strategy and exact verification requirements. OpenAI Codex contributed to the mathematical arguments, literature review, algorithms, software, numerical experiments, Lean proofs and manuscript. The numerical counts are from actual program runs. Independent checking is welcome.

The project software is available under the [MIT license](LICENSE). The manuscript is shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Sources of previously published constructions are credited above.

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
