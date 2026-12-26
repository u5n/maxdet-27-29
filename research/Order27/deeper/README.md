# Order 27 beyond the three-deletion theorem

This appendix gives an ordinary mathematical argument with finite calculations in [Python](verify.py) and [C++20](frontier.cpp). **Its numerical conclusions have no Lean proof in this delivery.** They strengthen the bound in [the Lean development](../README.md) if one accepts this external enumeration. All assumptions and tests used by the enumeration are spelled out below. None of the compiled theorems depend on the appendix.

An independent [induced-path argument](COGRAPHS.md) appears alongside the deletion search in this directory. The cograph conclusion only uses the shared archive and local tests, not the numerical deletion bounds.

## Results

Let $G$ be a symmetric, positive definite matrix of order 27 with diagonal 27 and integral off-diagonal entries congruent to $-1\bmod 4$. Use

$$
D(G)=\det(G)/4^{26},\qquad R=198087192576.
$$

Write $d(G)$ for the least number of simultaneous row and column deletions after which every off-diagonal entry is $-1$ or 3 and the 3-graph is a disjoint union of cliques, including isolated vertices. For the shapes in the table begin with three copies of $K_4$ and three of $K_5$. Within each clique turn the indicated number of **pairwise disjoint** 3-edges into $-1$ entries. Each maximum in the table is unique up to simultaneous row and column permutation.

| Constraint | Maximum $D$ | Matching sizes |
|---|---:|---|
| $d\ge 4$ | 41008724608407416340480 | $(2,1,1,0,0,0)$ |
| $d\ge 5$ | 40745658448315621785600 | $(2,2,1,0,0,0)$ |
| $d\ge 6$ | 40473741836494213632000 | $(2,2,2,0,0,0)$ |

In particular the fourth missing edge does **not** go into a five-vertex clique. The best fourth-layer graph already contains a four-cycle. The fourth-layer scan uses the cutoff $40993657367579217100800$, strictly below the winner and equal to the value for $(1,1,1,1,0,0)$. At or above that cutoff there is also a fourth-layer example with two four-cycles, of value $41000073362986829414400$. The component degree sequences in the run log distinguish all three shapes.

Write $M=40473741836494213632000$ for the last maximum. If $X$ is a sign matrix of order 27, then

$$
\frac{|\det X|}{2^{26}}\le\lfloor\sqrt M\rfloor=201180868465.
$$

There is a second conclusion specifically at the much lower threshold $R$. Normalize $X$ so that all row and column products equal $+1$. If $|\det X|\ge 2^{26}R$ and **either** $XX^T$ or $X^TX$ has $d\le 2$, then $|\det X|=2^{26}R$ and both Grams are permutations of the standard $6+7+7+7$ model. In particular **no** such Gram has $d=2$ exactly. The new finite work concerns $d=2$. The case $d\le 1$ is [Four.deletion_iff](../Deletion.lean).

These conclusions leave a nonempty interval of possible improvements. The external enumeration does not prove $|\det X|\le 2^{26}R$, nor does it classify equality unconditionally.

## Reduction to a finite problem

A high relaxation has $D(G)\ge R^2$. By [High.entries](../Correction.lean) and [High.at_most_one](../OneException.lean), every high relaxation has ordinary off-diagonal entries $-1,3$ except for at most one exceptional pair with entry $-5$ or 7. The respective maxima in [exceptional_extremum](../Witnesses.lean) are

$$
40420537762168229068800 < M,\qquad
40117198483591004160000 < M.
$$

Consequently the table can be obtained using ordinary entries throughout. Each proposed winner is checked to be positive definite with the indicated determinant and deletion size. The latter is computed by hitting all exceptional pairs and all triples with exactly two 3-edges. Indeed, a graph is a disjoint union of cliques precisely when there is no induced path of length two. At each recursive call `depth` in [frontier.py](frontier.py) branches over each vertex of one still-unhit forbidden set.

For $r=4,5,6$, maximize $D$ over all relaxations with $d\ge r$. There are finitely many, since every off-diagonal entry has absolute value less than 27 by the positive principal minor on its endpoints. A maximum exists and is high by the explicit example. By [Extensions.one_step](../Repair.lean) a high nonclustered matrix can be strictly improved in the relaxation, keeping all entries outside one row and the corresponding column unchanged. Any such improvement of this maximum must have $d\le r-1$. Deleting those at most $r-1$ vertices and the changed vertex from the original matrix leaves a clustered core. Thus **every maximizer has $d=r$**. This reasoning uses only the relaxation, since the improving step can destroy a sign factorization. The [general Lean lemma](../Frontier.lean) formalizes this reduction separately.

Now let $G=XX^T$ for a normalized sign matrix. Then $D(G)=k^2$ where $k=|\det X|/2^{26}$ is integral by subtracting the first row from the others. Suppose $k>\lfloor\sqrt M\rfloor$. Then $D>M$, and the table excludes $d\ge 6$. Our square scans exclude the following cases.

| Exact distance | Cutoff on $D$ | Alphabet |
|---:|---:|---|
| 2 | $R^2$ | all high entries, including one possible exception |
| 3, 4, 5 | $M$ | ordinary, sufficient by the exceptional bounds |

The only possibility left is $d\le 1$, which forces $k=R$. This proves the external upper bound. Applying the same two-deletion scan to the transpose proves the assertion for either side at $R$. No step assumes that the historic archive is exhaustive.

A useful warning about possible further reductions comes from matching sizes $(2,2,2,2,1,1)$. The resulting matrix is positive definite with $d=10$ and $D=39256600278625399530000>R^2$. This is a nonsquare and so is no counterexample to a statement about sign matrices. It does show that distance 8, the largest distance among the archive rows, cannot be a universal limit in the high relaxation.

## Exact Schur formulas

Fix $d=r$ and choose a minimum deletion set. Its complement has size $m=27-r$ and is partitioned into cliques of positive lengths $L=(l_1,\ldots,l_s)$ in nondecreasing order. Every integer partition of $m$ is generated by first choosing the largest part, then recursively partitioning the remainder with that upper bound. Write $e$ for the all-ones column. The core and auxiliary integers are

$$
\begin{aligned}
C&=4A-ee^T,& A&=6I+\operatorname{diag}(J_{l_i}),\\
P&=\det A=\prod_i6^{l_i-1}(6+l_i),&
p&=\operatorname{lcm}_i(6+l_i),\\
f_i&=p/(6+l_i),& w&=\sum_i l_i f_i,\\
d_0&=4p-w,& D_0&=d_0P/p,\qquad z=24pd_0.
\end{aligned}
$$

Here $J_l$ has all entries one. In particular $d_0>0$, checked for every partition under consideration. The inverse on block $i$ of $A$ is $(I-J_{l_i}/(6+l_i))/6$. The rank-one determinant and inverse formulas give

$$
D_0=\frac{\det C}{4^{m-1}},\qquad
C^{-1}=\frac14\left(A^{-1}+
\frac{A^{-1}ee^TA^{-1}}{4-e^TA^{-1}e}\right).
$$

For a new column $x=4u-e$, put $X_i=\sum_{j\in i}u_j$ with $j\in i$ meaning membership in clique $i$. Ordinary columns have $u_j\in\{0,1\}$. Define

$$
\begin{aligned}
b_x&=\sum_i f_iX_i,&
\delta_x&=\sum_j(u_j^2-u_j),\\
a_x&=16\sum_i f_iX_i(l_i-X_i)+16p\delta_x,\\
F_x&=d_0(672p-24w-a_x)-6(4b_x+4p-2w)^2.
\end{aligned}
$$

For $y=4v-e$ define $Y_i,b_y$ likewise, and let $t$ be the entry connecting the two added vertices. Set

$$
\begin{aligned}
g_{xy}&=(6w-24(b_x+b_y)-16\sum_i f_iX_iY_i)d_0
              +6(4b_x-w)(4b_y-w),\\
Q_{xy}&=tz-g_{xy}-16pd_0\langle u,v\rangle .
\end{aligned}
$$

Direct substitution in the displayed inverse gives $F_x=z(27-x^TC^{-1}x)$ and $Q_{xy}=z(t-x^TC^{-1}y)$. Form the $r$ by $r$ matrix $S$ of these diagonal and mixed entries. If $B$ is the integer cutoff in a scan, then

$$
D(G)=D_0\frac{\det S}{(4z)^r},\qquad
\det S\ge T=\left\lceil B(4z)^r/D_0\right\rceil .
$$

The condition on $\det S$ is necessary whenever $D(G)\ge B$. For a positive definite $G$, $S$ is positive definite as well. All operations in this formula are over integers.

## Ordinary profiles and symmetry

The code in [frontier.py](frontier.py) and [frontier.cpp](frontier.cpp) uses the following exhaustive rules.

1. No new vertex can have an empty neighborhood in the core, or a neighborhood equal to a whole clique. Otherwise retain it along with the core and discard the other $r-1$ new vertices. This contradicts $d=r$. Call the forbidden profiles *simple*.
2. Hadamard's inequality requires $\prod F_x\ge T$. Find the largest permissible $F$ by searching for $F>0$ with $F^r\ge T$. If none exists the core is impossible. Then each column must satisfy $F\cdot F_{\rm max}^{r-1}\ge T$. During partial enumeration of $X$, the accumulated $a,b$ can only increase, so replacing the final square in $F$ by $\max(0,4b+4p-2w)^2$ gives a safe upper bound.
3. Among relabelings of the added vertices and permutations of equal-size cliques take the lexicographically greatest sequence of triples $(F_x,b_x,X)$. The triples are in nonincreasing order. Among adjacent equal-size cliques tied under all previously chosen columns, the next counts must be nonincreasing. Otherwise a swap would increase the sequence. The tests on `index` and `less & eq` implement necessary conditions for this choice.
4. Keeping this sequence fixed, maximize the sequence of integer neighborhood masks, using permutations within core cliques and permutations of columns of identical profile. For identical profiles the masks are nonincreasing. In a single clique, inspect bits from most to least significant. Among indices tied on the previous columns the new ones precede the new zeros. A transposition proves this by the same lexicographic argument. The classes of identical earlier bits are consecutive by induction. Boundaries within a clique occur at positions recorded by the bitwise OR of `mask ^ (mask << 1)` over earlier columns. The routines `add` and `choices` branch over exactly these runs, subject to the required total count. The cache key stores the lengths and counts above bit 31 and the split mask below it.
5. For each nonsimple mask find the core vertices at which toggling one bit would give the empty mask or one whole clique. Removal of any such vertex makes the new vertex simple on the remaining core. For two new vertices with a common such repair vertex, their joint extension after removing it is clustered if their remaining neighborhoods are equal for a 3-edge or disjoint for a $-1$ entry. These conditions include empty sets. The test in `step` detects that the XOR in the first case or the intersection in the second case is either zero or just one common repair bit. Removing that vertex and the other $r-2$ added vertices would suffice. Thus that choice of the joining entry may be skipped.
6. Enumerate both possible ordinary joining entries for each remaining pair, subject only to the determinant inequalities below. Compute the actual minimum deletion size of each relevant terminal. Several labelings or different minimum deletion sets may give the same orbit. Uniqueness at a maximum is tested by an explicit permutation with all $27^2$ entries checked.

## Why the interval pruning is rigorous

Use the unscaled Schur complement $S/z$. Enclose each entry between integer multiples of $1/H$ with $H=65536$. Initial bounds use floor and ceiling of the rational value. In a mixed entry, the overlap term has multiplier $16pd_0/z=2/3$. The two endpoints of this subtraction use opposite rounding directions.

For each pivot update $c\mapsto c-xy/h$ with $h>0$, the product $xy$ lies between the minimum and maximum of its four endpoint products. The division takes the endpoint of $h$ giving the appropriate outer bound, and rounds down for a lower bound and up for an upper bound. Concretely, if the smallest and largest scaled endpoint products are $s,L$, then subtract the floor of $s/h$ from the upper endpoint, using $h_{\rm hi}$ for $s\ge 0$ and $h_{\rm lo}$ otherwise. Add the floor of $-L/h$ to the lower endpoint, using $h_{\rm lo}$ for $L\ge0$ and $h_{\rm hi}$ otherwise. This is valid when $x=y$ as well. Every processed pivot has lower endpoint at least $H$ in scaled units, checked by an assertion before recursing.

For a positive definite completion every intermediate Schur complement is positive definite. Its diagonals decrease from at most 27. Its off-diagonal entries are bounded in absolute value by 27 by their principal minors of size two. Intersecting with $[-27H,27H]$ in scaled units preserves all possible completions. Empty intersections and nonpositive diagonal upper bounds are impossible.

Let $P^+$ be the product of the upper endpoints of the previous $t$ pivots. Let $a^+$ be the raw diagonal upper endpoint for the next profile and $e^+$ its current diagonal upper endpoint, possibly after only some previous pivots have been applied. Later pivots can only reduce this diagonal. The remaining $r-t-1$ raw diagonals are at most $a^+$ by the sorting rule. It follows from the factorization of the determinant into successive pivots that a branch can be dropped whenever

$$
P^+ e^+ (a^+)^{r-t-1} < \left\lceil B(4H)^r/D_0\right\rceil.
$$

Before starting a profile the same test uses $e^+=a^+$. Failure there ends the entire suffix by monotonicity. The use of an integer ceiling is justified because the product of the **upper endpoints** is integral. No assumption is made that the exact scaled pivots are integers.

The implementation keeps assertions enabled. All masks fit 32 bits since $m\le25$. The profile generator checks $p\le360360$, $0<d_0\le4p$, $0\le w\le4p$, hence $z\le96p^2<1.25\cdot10^{13}$. The sum $\sum f_iX_iY_i$ is at most $25w$. The mixed numerator products are promoted to signed 128-bit integers. Products of scaled interval endpoints are bounded by $(27H)^2<3.14\cdot10^{12}$ and the determinant bounds by $(27H)^6<2^{127}$. The code checks the input threshold against the product bound. The counters in [the log](check.log) are well below signed 64-bit range.

For the ordinary $r=2$ square scan only, the C++ filter applies an additional exact square test. Reduce $D_0/(4z)^2$ to $N/E$ by the Euclidean algorithm. The product $F_xF_y-Q_{xy}^2$ is computed in signed 128-bit arithmetic. Indeed $F_x,F_y\le 27z$ and $|Q_{xy}|\le 30z$ by Cauchy–Schwarz for $C^{-1}$, since both $F$ values are positive. Row subtraction in $G$ shows $4^{26}\mid\det G$, so $E$ divides this product. The code tests divisibility explicitly and bounds the quotient before multiplying by $N$. An exact binary search below $2^{42}$ suffices by the checked bound $D<2^{84}$.

Every surviving terminal is reevaluated in Python with arbitrary precision integers. The square scans use [square.py](square.py) for the small Schur determinant, and also recompute the full determinant whenever a relevant square is found. The relaxation scans recompute the full determinant on every interval terminal. The fraction-free elimination uses the identity for bordered minors with the preceding pivot as exact divisor. Remainders are checked and all required leading pivots are positive.

## Exceptional entries at distance two

The exceptional pair cannot lie inside the clustered core. [exceptional.py](exceptional.py) treats both possible positions relative to the two added vertices.

- If it joins the two new vertices, take $t\in\{-5,7\}$. Both ordinary profiles must be nonsimple. Sort the columns and equal-size cliques as before. For each clique of length $l_i$ enumerate the possible intersection sizes $o_i$ from $\max(0,X_i+Y_i-l_i)$ to $\min(X_i,Y_i)$. These choices determine the joint column up to permutation inside each clique.
- Otherwise label the column containing the exception $x$ and put the exceptional clique $j$ first among its peers. The exceptional coordinate has $u=\theta\in\{-1,2\}$. Thus $X_j-\theta$ ranges from 0 to $l_j-1$ and $\delta_x=2$. The contribution $16f_j[X_j(l_j-X_j)+2(6+l_j)]$ is at least $16p$, since $-1\le X_j\le l_j+1$. This gives $F_x\le d_0(672p-24w-16p)$. Bound the necessary $F_y$ using this estimate and then the necessary $F_x$ using the best remaining $F_y$. The special clique is accounted for before the ordinary ones, so subsequent increments to $a,b$ are nonnegative. Only the other cliques of equal size are ordered by their counts under $x$, then $y$. The ordinary profile for $y$ must be nonsimple. At the exceptional coordinate enumerate $v=\epsilon\in\{0,1\}$. In that clique subtract $\theta,\epsilon,1$ from $X_j,Y_j,l_j$ respectively before forming its intersection range. Now $\langle u,v\rangle=\theta\epsilon+\sum o_i$ and $t\in\{-1,3\}$.

In both cases $|Q_{xy}|\le\lfloor\sqrt{F_xF_y-T}\rfloor$ bounds the total overlap by an exact integer interval. The determinant depends only on this total. For each square surviving this test, expand **all** individual intersection choices with that total. Discard distance-one cases by checking the two possible deletions of an exceptional endpoint. The code tests equality of closed neighborhoods of every adjacent surviving pair, equivalent to being a disjoint union of cliques. The general hitting-set procedure independently checks $d=2$ for all remaining matrices.

## Square candidates and the prime test

[cover.py](cover.py) checks a concrete permutation to a specific excluded archive entry or supplies a rational obstruction. Here is a short justification of the latter.

For an odd prime $p$ let $u(a)=p^{-v_p(a)}a$ be the unit part of a positive rational $a$. Give $a$ mark zero when $v_p(a)$ is even. For odd valuation take the Legendre symbol of the residue of $u(a)$ if $p\equiv3\bmod4$, with values $\pm1$ in $\mathbb Z/4$. If $p\equiv1\bmod4$, take 0 for a square unit and 1 for a nonsquare unit, in $\mathbb Z/2$.

The sum of marks of a positive rational diagonal form is invariant under permutation, square rescaling of an individual coefficient, and

$$
(a,b)\longmapsto(a+b,ab(a+b)).
$$

For the last assertion consider the valuations. If they differ, the unit class of the smaller-valuation term is that of $a+b$, and the class of the other term is preserved in the second output up to a square. Corresponding parities are unchanged. If they coincide without cancellation in the sum, all parities agree and the product of the two unit classes is unchanged modulo squares. For two signs $\pm1$ their sum modulo four depends only on their product. For square indicators modulo two the same product determines their sum. Finally, if there is cancellation, the original units are negatives up to a square and the new units are also negatives up to a square, since the ratio of the new coefficients is $ab$. Each pair has equal valuation parity within the pair. Its mark sum is zero because $-1$ is a nonsquare for $p\equiv3\bmod4$ and a square for $p\equiv1\bmod4$.

The binary change uses the orthogonal vectors $(1,1)$ and $(b,-a)$. To see that these checks suffice, prescribe the first vector of a second rational orthogonal basis. Scale the original basis vectors on its support so that it is their sum. Merge the summands two at a time by this binary change. One obtains the prescribed vector and an orthogonal basis of its complement. Induction inside the complement proves the claimed invariance between arbitrary rational orthogonal bases.

For leading principal determinants $\Delta_i$, $\Delta_0=1$, rational elimination gives diagonal entries $\Delta_i/\Delta_{i-1}$, of square class $\Delta_i\Delta_{i-1}$. The code computes these integers by fraction-free elimination. If $G=XX^T$ with $X$ invertible over the rationals, then its form is congruent to the identity. Every mark sum must vanish. The program only uses a prime after checking primality and exhibiting a nonzero sum. Among the supplied prime witnesses the counts for $3,5,7,11,13,23,41,79,367$ respectively are $1049,138,119,79,18,2,6,1,1$.

For each other candidate, the supplied permutation $\sigma$ satisfies $G_{ij}=H_{\sigma(i),\sigma(j)}$ for a particular archive row $H$ with index different from 2761. All entries are compared, so there is no logical reliance on completeness of isomorphism search or on a hash collision assumption. [Archive27.classify_permuted](../../Archive27/Main.lean) therefore rules out a sign factorization. The link from the historic compressed archive to the Lean literals is checked separately by [verify_inputs.py](../../Archive27/verify_inputs.py).

## Audit trail

Run from the repository root with Python 3.10 or later, assertions enabled, and a C++20 compiler supporting signed 128-bit integers as in GCC. There are no external Python packages.

```sh
python3 -B research/Order27/deeper/verify.py
```

This builds a temporary filter, regenerates the tables and compares them byte by byte. Use `--emit DIR` with a new directory to inspect fresh tables. The [recorded default run](check.log) includes compiler versions and source hashes. To check the link from the historic archive to the separate Lean development, follow the [Archive27 verification instructions](../../Archive27/README.md). The default command above runs no Lean process.

The relaxation scans yielded the following counts, where profiles are counted per core and the raw multiset count is $\sum_L \binom{n_L+r-1}{r}$ for $n_L$ active profiles of a core. This number excludes all later bit-mask and joining-entry choices. Each surviving presentation is checked, including multiple presentations of one matrix.

| $r$ | Cores | Active cores | Profiles | Raw multisets | Interval terminals | High enough and $d=r$ |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1,255 | 463 | 58,157 | 71,085,966,914 | 15 | 6 |
| 5 | 1,002 | 583 | 227,454 | 1,221,411,928,504,074 | 63 | 3 |
| 6 | 792 | 583 | 560,514 | 29,241,426,406,146,286,385 | 902 | 4 |

The square scans gave the following figures. Some terminals have distance below the requested one and are handled by another scan. Others are strictly below cutoff on exact recomputation.

| Scan | Interval terminals | Squares at required distance and cutoff | Prime | Archive |
|---|---:|---:|---:|---:|
| Ordinary 2 | 19,736,557 | 1,786 | 1,276 | 510 |
| Exceptional 2 | exact overlap search | 75 | 64 | 11 |
| Ordinary 3 | 577,733 | 81 | 73 | 8 |
| Ordinary 4 | 364,136 | 0 | 0 | 0 |
| Ordinary 5 | 32,170 | 0 | 0 | 0 |

The exceptional search tests 11,750,942 profile pairs for an exceptional joining entry and 498,344 for an exception in a new column. There are 381,750 qualifying total-overlap scores. Two expanded square presentations have distance one. Among the 75 remaining, 74 have an entry $-5$ and one has an entry 7.

[coverage.tsv](coverage.tsv) records the 1,942 relevant square presentations after exact checks. `serial` is one-based within the named scan. The fingerprint is SHA-256 of the space-separated decimal strict lower triangle in row order, with no final newline. `witness` gives a prime or the zero-based archive index followed by 27 zero-based permutation images. The archived matches for ordinary distance two hit 395 row indices, of which 389 are needed when the first verified match is chosen. The exceptional cases hit six more. All eight archive matches for ordinary distance three use row 1576. These figures describe this enumeration and do not justify extrapolation beyond it.

As a separate audit, [repetitions.tsv](repetitions.tsv) gives 99 distinct archive indices with an explicit permutation to an earlier index at the same label. Each map is checked on all entries. Thus the 3,868 indexed matrices represent at most 3,769 simultaneous-permutation classes. The count of verified indices and the statement [Archive27.classify](../../Archive27/Main.lean) about each indexed matrix are unaffected. The table has no role in the upper-bound argument.

## Checking the terminal matrices directly

[triangles.tsv](triangles.tsv) supplies all 1,942 matrices in the same order as [coverage.tsv](coverage.tsv). Entries of the strict lower triangle are read in row order and encoded by `x`, `0`, `1`, `2` for $-5,-1,3,7$, respectively. To regenerate these matrices and compare them with the supplied file, use [triangles.py](triangles.py). Its [log](triangles-check.log) records a separate run of the four square scans and the exceptional search.

For a shorter audit, [review.py](review.py) uses only standard-library modules. It validates every fingerprint, determinant, positive pivot and supplied obstruction with reversed elimination order and rational arithmetic. For deletion distances two and three it verifies the indicated core and explicitly rejects every smaller deletion of size one or two, respectively. It also checks the 99 duplicate-index permutations and the additional cograph tables. The [review log](review.log) is a terminal check only.

```sh
python3 -B research/Order27/deeper/review.py
python3 -B research/Order27/deeper/triangles.py
```

## Next formalization step

The largest logical gap between the Lean bound and the external bound is a coverage proof for the enumeration, including symmetry breaking. A practical first target is the 1,861 square presentations at exact distance two. The endpoint predicates can reuse the checked archived exclusions, and the two odd-prime cases of the mark proof can share the rational diagonalization argument. The main cost is proving coverage of the product and overlap pruning at the lower cutoff. For the larger distances, an exact branch certificate using the current Schur complement plus explicit outward integer bounds could transfer the interval proof without putting C++ or the enumeration order into the trust base. None of these proposed additions establishes global optimality without a further reduction of the interval and coverage of the remaining distances.

