# External checks of the 29 by 29 Solomon witnesses

The executable tests below can be run on an ordinary Python 3.11
installation. From the repository root run

```sh
bash research/Archive29/Packed/verify.sh
```

The script reads the two census tables under [Census](../Census/README.md),
reconstructs proposed witnesses in a temporary directory, checks both
Grams and the distinguishing invariants, then compares the supplied
index maps byte for byte.

These are external integer checks. The 4,918 H-classes, 2,627 HT-classes
and 336 self-dual classes were reported previously on
[R. P. Brent's order-29 page](https://maths-people.anu.edu.au/~brent/maxdet/order29/).
The present computations use independently generated representatives.
They only concern the prescribed Gram and make no claim of global
optimality or historical priority.



### Reading the boundary

Call the classes $A,B,C,D,E$ in block order. The matrix is standardized
so the number of positive entries in each row and column is
$11,13,9,9,11$ by class. In the ten special positions $B,C,D$ the
three diagonal blocks are positive off the diagonal and negative on
it. Entries between these three different blocks are negative.

All row products and column products are positive. Hence signed
equivalence reduces to permutation equivalence by
[remove_signs](../Census/Structure.lean). Among the weight-11 rows,
an ordinary row of $A$ has Hamming distance 14 to every weight-13 row.
The singleton has distance 16 to them. Weights alone distinguish
$B$ from $C\cup D$. The matched pairs in the special square are
precisely the negative entries whose endpoints are linked within that
square by a positive path of length three. Therefore the permutation
on the ten special rows agrees with that on the ten special columns.

### An invariant that separates the witnesses

For an ordinary cell $(i,j)$ let $P_i$ be the positive positions of
row $i$ on the ten special columns. Let $R_j$ be the analogous set of
positions for column $j$. Give the cell color

$$
3|P_i\cap R_j\cap B|+|P_i\cap R_j\cap (C\cup D)|
 +9\,\mathbf 1_{X_{ij}=1}.
$$

Four binary relations $L_1,\ldots,L_4$ on the ordinary $18\times18$
square use bit sets encoded by $140361,122209,110220,14444$ in that
order. A color in $0,\ldots,17$ is selected if its bit is one, with bit
zero least significant. These choices are parameters of the
separating test. They carry no probabilistic assumptions.

For each matched point $k$, let $u_i=\mathbf 1_{k\in P_i}$ and
$v_j=\mathbf 1_{k\in R_j}$. Over the two-element field compute

$$
 a=L_1v,\quad b=L_2^{\mathsf T}u,\quad
 c=L_3(b+v),\quad d=L_4^{\mathsf T}(a+u).
$$

The four support sizes form one key
$|a|+32|b|+32^2|c|+32^3|d|$. The computation tracks each vector through the
ordinary row and column permutations. The ten keys are permuted by
the common special permutation. Sorting the keys and interpreting
the resulting list as base-$2^{20}$ digits, least significant first,
gives an H-invariant code. Strict increase along the table is checked
by integer arithmetic. This proves separation for the supplied witnesses,
without relying on collision estimates or a general completeness
property of the code.

### Orientation and symmetry

Let $x_i$ and $y_i$ be the codes of matrix $i$ and its transpose.
If $i$ and $j$ are equivalent after transposing one of them, then
$x_i=y_j$ and $y_i=x_j$. On the subset $x_i\le y_i$, this forces
$x_i=x_j$ and hence $i=j$. The checks count 2,627 choices with weak
inequality and 2,291 with strict inequality.

Separately, the ten involutions in `polarities` are tested as column
permutations. We select every position where at least one of them
makes the full matrix symmetric. There are 336 such positions. Each
has $x_i=y_i$ by transport. The 2,291 strict positions and their
transposes, together with these 336 symmetric realizations, give the
family of $336+2(2{,}291)=4{,}918$ examples. In this particular
selection of one symmetric representative per self-dual class,
326 have trace $1$ and ten have trace $-7$. The eight classes
allowing both trace values are counted below in greater detail.


### External refinement of the self-dual table

A separate check reconstructs the symmetric representatives and
their classes under simultaneous permutations.

```sh
python3 -B research/Archive29/Packed/polarities.py
```

Given an H representative $X$, any normalized symmetric realization
of that class can be brought to $Y_{ij}=X_{i,\pi(j)}$ by a simultaneous
permutation. Since the two Grams of $X$ coincide, $\pi$ preserves the
Gram. Its restriction $t$ to the ten special positions belongs to
the boundary group described in [Census](../Census/README.md).
It is an involution. Indeed the special square has the form $D-I$ in
positive-entry notation, with $D$ the equivalence relation of being
in the same block. The block permutation is either trivial or swaps
the two blocks of size three. Hence $D_{i,t(j)}$ is symmetric, so
symmetry of the adjusted square forces $i=t(j)$ exactly when
$j=t(i)$. The ordinary part of $\pi$ is then determined by the
row and column labels because there are no repetitions.

The script tries every such $t$ and verifies symmetry entrywise.
An automorphism $(\alpha,\beta)$ of $X$ acts by
$\pi\mapsto\beta\pi\alpha^{-1}$. On the special points this is
conjugation by the common special permutation. Two resulting
symmetric matrices are simultaneously permutation-equivalent
exactly when their permutations lie in the same orbit.

Across 336 external H representatives, the check finds 548 suitable
column permutations and 408 simultaneous-permutation orbits. Of
these orbits, 398 have trace $1$ and ten have trace $-7$.

| Number of trace-$1$ orbits | Number of trace-$-7$ orbits | H classes |
|---:|---:|---:|
| 1 | 0 | 262 |
| 2 | 0 | 64 |
| 0 | 1 | 2 |
| 1 | 1 | 8 |

These orbit counts are external. [symmetric.txt](symmetric.txt) gives
the packed position, the external H class and an orbit index within
that class, all zero-based.


### Direct cross-check and labelled count

[direct.py](direct.py) starts with the 336 complete sign matrices
from the packed array and the proposed 408 symmetric representatives.
It uses neither the boundary-group generators nor the label decomposition
in its search. For each square $X$ it builds a bijection $\pi$ one point
at a time. At $i\mapsto j$ it removes from each remaining $k$ the
candidate images $\ell$ that violate
$$
G_{ik}=G_{j\ell},\qquad X_{i\ell}=X_{kj}.
$$
The Gram equation also excludes $\ell=j$ since no off-diagonal entry
is 29. Splitting on each image of a least-choice point in turn enumerates
every possible $\pi$. A separate simultaneous-isomorphism search solves
$Y_{ik}=Z_{\pi(i),\pi(k)}$ and checks the diagonal. It matches every
resulting symmetric matrix to exactly one supplied orbit for that
H-class and counts all automorphisms of each representative.

[representatives.txt](representatives.txt) records the 408 matrices.
Each row contains the representative index, H-class index, trace,
order of the simultaneous automorphism group, number of admissible
column permutations in the orbit, and 29 integer row masks.
Indices start at zero. Bit $j$ of mask $i$ is 1 exactly where the
entry in column $j$ of row $i$ is $+1$.

| Order of the simultaneous automorphism group | 1 | 2 | 3 | 6 |
|---|---:|---:|---:|---:|
| Orbits | 260 | 142 | 4 | 2 |

For the **fixed labelled Gram** $G$ in block order, the permutation group
preserving $G$ has order $18!\,4!\,(3!)^2\cdot2$. Indeed the edges of
value $-3$ form a four-leaf star and the edges of value $5$ form
$K_{3,3}$. The other 18 vertices are isolated in these two graphs.
A simultaneous permutation between two symmetric solutions with this
fixed Gram is necessarily in this group. If $a(Y)$ denotes the
simultaneous stabilizer order of an orbit representative, the sum of
$1/a(Y)$ is $980/3$ for trace $1$ and $6$ for trace $-7$.
Orbit-stabilizer therefore gives the labelled counts below.

| Trace | Normalized symmetric matrices with this exact Gram |
|---:|---:|
| $1$ | 3,614,011,909,409,341,440,000 |
| $-7$ | 66,379,810,580,987,904,000 |

For a symmetric matrix with this Gram every pair of rows has even
Hamming distance. Consequently all row and column products agree.
Global negation exchanges the two normalizations. The count without
a prescription on products is exactly twice the sum above.
All of these classifications and counts are external and depend on
the exhaustive table described in [Census](../Census/README.md).


### The two possible spectra, independently of the counts

This is a mathematical argument using the proved class-sum table in
[Solomon.lean](../Solomon.lean). The spectral deduction itself is
given here in prose. It applies without assuming the enumeration of
H classes.

Let $X$ be **any** symmetric sign matrix with the prescribed Gram in
block order. After one global sign, all row and column products are
positive. Write $U$ for the five-column incidence matrix of the row
partition. By the class-sum theorem and symmetry, the column partition
agrees with the row partition up to a possible exchange of the two
size-three classes. This follows also from the four-leaf star and
the $K_{3,3}$ in the Gram. Thus

$$
U^{\mathsf T}X=W U^{\mathsf T},\qquad
W\in\{V,VS\},
$$

where $V$ is the table in [SolomonValues.lean](../SolomonValues.lean)
and $S$ interchanges coordinates $C,D$. The rational kernel
$\ker U^{\mathsf T}$ has dimension 24 and is $X$-invariant. Since
$X^2=28I+UC_{320}U^{\mathsf T}$, the restriction to that kernel
squares to $28I$. Its characteristic polynomial is $(t^2-28)^{12}$,
because the two roots of this rationally irreducible quadratic have
equal multiplicities.

The quotient has action $W$. On the line spanned by $e_C-e_D$ its
eigenvalue $\lambda$ is $4$ for $V$ and $-4$ for $VS$. The action
on the complementary subspace with equal $C,D$ coordinates is the
same for both choices. Direct expansion gives the full polynomial

$$
\chi_X(t)=(t^2-28)^{12}(t-\lambda)
\left(t^4+3t^3-72t^2-108t+1280\right).
$$

The quartic has one root in each interval $(-8,-7)$, $(-6,-5)$,
$(4,5)$ and $(6,7)$, by the alternating signs at each pair of
endpoints. This determines the inertia as well as the trace.

| $\lambda$ | Trace | Positive eigenvalues | Negative eigenvalues | $\det X/(2^{28}7^{12})$ |
|---:|---:|---:|---:|---:|
| 4 | 1 | 15 | 14 | 320 |
| −4 | −7 | 14 | 15 | −320 |

[spectrum.py](spectrum.py) repeats the five-dimensional expansion
with integer coefficients. It also checks $X^2$, symmetry, products,
class sums and traces on the 408 matrices in the supplied table.
To replay only these checks from the repository root, run

```sh
python3 -B research/Archive29/Packed/spectrum.py
```
