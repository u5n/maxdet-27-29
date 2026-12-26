# A sharp determinant theorem for 26 to 28 rows or columns

For an order-29 sign matrix, a panel is a subset of rows whose pairwise inner products have absolute value one. A column panel means a row panel after transposition. The Lean definition is `Exact.DoublePanel.Panel`.

**Result.** For each $n\in\{26,27,28\}$, the maximum absolute determinant among matrices with an $n$-row or an $n$-column panel equals

$$2^{28}\,315\,7^{12}=1\,170\,380\,056\,049\,630\,576\,640.$$

The theorem `Panel26.Hull.exact_panel` in `Sharp.lean` gives the upper bound and a witness. One matrix has a 28-row panel and a 26-column panel simultaneously. Smaller subsets give all stated row sizes. Transposition gives the corresponding column result. The theorem alone provides no upper bound on a matrix whose largest panels on both sides have size at most 25.

## Two branches of the proof

Choose 26 rows and orient them so that their Gram is $28I+J$. The proof uses `Exact.DoublePanel.prepare` on nonsingular matrices. It handles a zero determinant separately.

* With a constant column on the oriented rows, `Panel26.full` constructs three integer kernel vectors $p,q,r$. They are orthogonal with respective squared lengths $14,14,1512$. For three remaining sign rows $x,y,z$, first project onto $p,q$. If one of the three absolute $2\times2$ minors exceeds 378, it equals 392, and the other two are divisible by 28. The continuous envelope would allow $392,98,98$. Its last two values violate this divisibility. The integer gap estimate in `Discrete.lean` and `Cap.lean` proves that the absolute projected triple product is at most 70,559, strictly below $315\cdot224$. In particular an extremal oriented panel cannot have a constant column.
* Otherwise the preceding frame and integer factorization results plus `Panel26.Counts.classification` give a profile in the finite family used here. The scale is $r=2$ or $3$. There are 102 listed profiles across three parameter choices. Each profile expresses the multiset of 29 column triples of the three kernel vectors, up to reversing all three signs independently at each column. `Family.lean` specifies this via testing all integer-valued functions invariant under that reversal. The triple product bound in this branch is $315\cdot224\cdot r^3$. The preceding volume identity then yields the determinant bound.

## Small certificates for a three-dimensional optimization

For a profile with columns $a_i$ and multiplicities $m_i$, a signed sum has support in direction $d$ bounded by

$$H(d)=\sum_i m_i |d\cdot a_i|.$$

For this linear optimization it suffices to consider sums $\sum_i \epsilon_i m_i a_i$ with each $\epsilon_i\in\{-1,1\}$. The checker fixes the first sign to account for the absolute value of the determinant. It generates all such endpoints in Lean and checks that each endpoint $u$ has a certificate

$$D u = a v_i+b v_j+c v_k,\qquad D>0,\quad |a|+|b|+|c|\le D.$$

Here $V=(v_i)$ is a proposed list of vectors. The checker does not require an external proof that they are extreme points. For each unordered pair in $V$, the checker requires $H(v_i\times v_j)\le 315\cdot224\cdot r^3$. By linearity, the endpoint certificates extend the pair test to the first two arbitrary signed sums. The third signed sum is handled directly by the support inequality. The key theorem is `Panel26.Hull.from_certificate` in `Sound.lean`.

The 17 batches contain 18,320 endpoint certificates and 30,520 unordered pair tests. Each list has at most 38 proposed vertices and at most 512 endpoints. The batches use ordinary kernel reduction. The Python generator finds faces with normals given by cross products, triangulates them, and solves the resulting $3\times3$ systems by integer cofactors. Only the generated data enter the mathematical proof. No properties of the generator are assumed.

## Reproduction

From this directory, run the following with standard Python to reconstruct the corresponding data and compare them byte for byte.

```sh
python3 -B roundtrip.py
```

The driver runs `profiles.py`, `generate.py` and `attain.py` to check the profile list, all 17 batches, and the extremal witness. The profile enumerator is included in `shapes.py`, so the check needs no exploration files or network access. Invoke any one of the three generators directly with `--write` to replace the corresponding generated files. The witness generator starts from a Paley matrix of order 28 over the field defined by $t^3-t-1$ over $\mathbb F_3$. It changes orientations, deletes a row, adjoins a column, reflects four coordinates, adds two rows and chooses column pivots. `Attain.lean` directly checks signs, both panel assertions, and a triangular multiplier determinant certificate. The proof does not need a theorem about Paley matrices. We make no claim of priority for the example.

For a Lean rebuild with the repository toolchain and Mathlib dependency cache available, change to `supplements/MaxDetLean` and run

```sh
lake env python3 -B ../../research/check.py --group Panel26.Hull.Sharp --replay
```

The local logs record smaller checks using already-built imports. `generation.log` records the data comparison, `check.log` covers anchor counting, scalar factorization and the 3D certificate modules, and `remaining.log` covers the strict constant-column gap, the sharp theorem and the later 25-row completion modules. The separate kernel replay is LeanChecker replay using the same Lean kernel.
