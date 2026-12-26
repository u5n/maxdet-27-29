# A sharp low-rank result at order 29

**Proof status.** [Sharp.lean](Sharp.lean) contains an unconditional
Lean proof at shifted rank **at most three**, including a witness.
It also proves the sharp rank-four statement from one explicit
hypothesis, `Tetra.Coverage`. Sections 1–4 below establish that
hypothesis by a mathematical proof with exact external computations.
The resulting rank-four theorem is a computer-assisted theorem. Formal
verification of the entire generation argument remains open here.
The low-rank enumeration below does not read the 1,062,989-entry
archive or require an unconditional maximum determinant theorem.

Let $X$ be a $29\times29$ sign matrix, $G=XX^{\mathsf T}$ and
$A=G-28I$. Use rank over $\mathbb Q$.

**Result.** Among matrices with $\operatorname{rank} A\le4$ the exact maximum is

$$|\det X|=2^{28}\cdot315\cdot7^{12}=1170380056049630576640.$$

All equality cases have shifted rank **three**. Up to exchanging row and
column Grams there are exactly two pairs of normalized Gram types. Both
are attained. The sign matrices at equality can be constructed from
order-28 Hadamard matrices with a distinguished set of three columns,
and the construction can be reversed. Consequently a matrix at or above
the Solomon value has shifted rank at least five. The upper bound at
shifted rank **exactly four** is $2^{28}\cdot308\cdot7^{12}$ by integrality.
No attainment of this last bound is asserted.

A [separate elementary argument](minimum.md) proves that every
order-29 sign matrix, including a singular one, has shifted rank at
least three. Thus the displayed optimum also gives the exact maximum
at the smallest possible rank.

The direct construction belongs to the setting of Orrick and Solomon,
[Large-determinant sign matrices of order 4k+1](https://arxiv.org/abs/math/0311292),
especially Sections 2, 3 and 5. In their scale the one-sided value here
is $45\cdot7^{13}$. Their Section 6 covers a two-sided construction for
the larger Solomon value. This note examines the low-rank restriction
and the converse at equality. We have not established priority.

## Verification

From the repository root, use Python 3.11 or later and a C++17 compiler
supporting signed 128-bit integers. The default compiler is g++. The
two switches below enable the full independent Bareiss run at the 322
threshold and undefined-behavior sanitization of the C++ checks.

~~~sh
python3 -B research/Tetra/verify.py --full --sanitize
~~~

Both sweeps use only integer tests. The two mathematical thresholds
use exact rational comparisons. The main outputs are recorded in
[the full log](../logs/tetra-full-final.log). The independent computation
has its own [description](independent/README.md).
To validate the Lean proofs use the matrix supplement's
4.36.0 environment as explained in [the research guide](../README.md).

### Scope of the Lean proof

* [Trine](../Trine/README.md) uses a different argument at shifted rank
  three. It relies on integral bilinear forms and a short calculation
  in five scalar moments. It avoids the rank-four profile generation.
  [Sharp.lean](Sharp.lean) transports rank across signed normalization
  and transposition. The theorems `three_sharp`, `at_least_four` and
  `extremal_panels` have no archive or coverage premise. At equality
  in the rank-three theorem each side must have a panel of size at
  least 26. See the [strict build](../logs/final-sharp.log).
* [Finite.lean](Finite.lean), [Matrix.lean](Matrix.lean) and
  [Witness.lean](Witness.lean) prove the exact directed pair theorem
  for the 67 supplied types. [Reverse.lean](Reverse.lean) and
  [Inverse.lean](Inverse.lean) derive the required row sums and an
  actual order-28 Hadamard matrix with marked triples from any
  such realization in the stated orientation. These five modules
  passed a [separate kernel replay](../logs/tetra-replay.log).
* The single missing formal premise in `four_sharp_if_covered` is
  that the shifted row Gram of every normalized sign matrix of shifted
  rank at most four reaching the displayed threshold is described by
  one of the 67 inputs. Applying this premise to the transpose uses
  the formal rank identity for nonsingular X. No test of just those
  67 inputs implies coverage by itself.

## 1. Four eigenvalues and a short integer interval

For the maximum it suffices to consider nonsingular $X$. Multiply
rows and columns by signs so that every row product and every column
product is one. In odd order this is done using the original row
products, column products and total product. It preserves absolute
determinant and both shifted ranks. All entries of $A$ are now one
modulo four and the diagonal is one. In the expansion of
$\det(28I+A)$ every term involving five or more columns from $A$
vanishes. Hence $28^{25}\mid(\det X)^2$. Subtracting a row from every
other row gives $2^{28}\mid\det X$, so

$$|\det X|=2^{28}\cdot7^{13}k,\qquad k\in\mathbb N.$$

For an upper and equality argument assume $k\ge45$. Remove 25 copies
of the eigenvalue 28 from $G$, leaving four positive eigenvalues
$\lambda_i$ with sum $a=141$ and product $448k^2$. Their arithmetic
mean gives $k<59$.

Set $w(t)=(t^2-1)/8$, $E=\sum_{i<j}w(A_{ij})$, and
$d_i=\sum_jw(A_{ij})$. These are nonnegative integers. Directly,

$$\operatorname{tr}(G^2)=25201+16E,\qquad
S=4\sum_i\lambda_i^2-a^2=2523+64E.$$

Here is a self-contained variance estimate for four positive numbers.
It can also be deduced from the sharp variance inequality of
[Burt Rodin](https://arxiv.org/abs/1409.0162). For any eigenvalue $u$,
AM–GM gives $27\cdot448\cdot45^2\le u(141-u)^3$. The right hand
side increases up to $141/4$ and then decreases. At both 11 and 71
it is too small. Therefore $11<u<71$ and
$\sum \lambda_i^2<82\cdot141-4\cdot781=8438$.

Write $4\lambda_i$ as the four expressions $a\pm x\pm y\pm z$
with an even number of minus signs. For instance
$x=\lambda_1+\lambda_2-\lambda_3-\lambda_4$. The inverse transform
gives $S=x^2+y^2+z^2$. Set $t=\sqrt{S/3}$ and
$u=|xyz|^{1/3}$. The preceding estimate gives
$0\le u\le t<a/2$. Expanding the product,

$$256\prod_i\lambda_i =
a^4-2a^2S+S^2+8axyz-4(x^2y^2+y^2z^2+z^2x^2).$$

The final two terms are at most $8au^3-12u^4$ by AM–GM. This
increases for $0\le u\le a/2$. Replacing $u$ by $t$ yields

$$256\cdot448 k^2\le(a+3t)(a-t)^3.$$

The right hand side decreases for $0\le t\le a$. It is strictly too
small for $k=45$ at $t=237/5$, and for $k=46$ at $t=907/20$.
Consequently $E\le65$ in the first case and $E\le56$ whenever
$k\ge46$. In particular $|A_{ij}|\le21$ throughout. The script
checks all endpoint comparisons using integers and fractions.

## 2. The least expensive row

Choose $o$ with $d=d_o$ minimal, so $29d\le 2E$ and $d\le4$.
Put $r_i=A_{oi}$ and $H=(A-rr^{\mathsf T})/4$. The latter is
integral and symmetric, satisfies $H_{ii}=-2w(r_i)$ and has rank
at most three by the Schur complement at $o$. The ordinary points
are $O=\{i:r_i=1\}$, with $g=|O|\ge29-d$. This includes $o$.

Call a subset a panel when its principal submatrix of $A$ consists
of ones. A panel of size $b$ gives $bd\le E$, since the incident
edges counted by the $b$ row prices have no internal contribution.
An ordinary point $i$ is active when $H_{i\ell}\ne0$ for some
ordinary $\ell$. Its zero neighborhood inside $O$ is a panel. Indeed
if $p,q$ are both in that neighborhood with $H_{pq}\ne0$, the
principal determinant of $H$ at $(p,q,i,\ell)$ is
$H_{pq}^2 H_{i\ell}^2\ne0$, impossible.

Write $z_0$ for the number of inactive ordinary points, at least one.
All prices of inactive points are incurred against exceptional points.
At $d=4$ every panel has size at most 16. Every active point thus has
at least $g-16\ge9$ ordinary neighbors with positive price. It follows
that $E\ge4z_0+9(g-z_0)/2\ge100$. At $d=3$ the corresponding
bounds are 21 for a panel and 5 for the minimum number of neighbors,
giving $E\ge3z_0+5(g-z_0)/2>65$. Both are impossible. We have proved

$$d\in\{0,1,2\},\qquad g=29-d,\qquad r_i=-3\ \text{for }i\notin O.$$

## 3. The branch with an ordinary edge

Suppose $p,q\in O$ and $c=H_{pq}\ne0$. Then $1\le |c|\le5$.
Define $x_i=H_{qi}$ and $y_i=H_{pi}$. Removing the invertible
two-by-two pivot gives a symmetric integral matrix of rank at most one

$$L=cH-xy^{\mathsf T}-yx^{\mathsf T}.$$

Its diagonal is even. The identity $L_{ij}^2=L_{ii}L_{jj}$ implies
that all entries are even. If $L$ is nonzero, write a nonzero
diagonal entry of $L/2$ as $m z_b^2$ for a signed squarefree
integer $m$ and $z_b>0$. Every nonzero diagonal entry has the same
sign and squarefree part by the two-by-two identities. Choose the
signs of $z_i$ so that $(L/2)_{bi}=m z_b z_i$. All other entries
are then $m z_i z_j$ by rank one. For $L=0$ take $m=0$ and $z=0$.

Each point now has four integral coordinates $v_i=(r_i,x_i,y_i,z_i)$.
They satisfy

$$x_i y_i+m z_i^2=-c w(r_i),\qquad
A_{ij}=r_i r_j+\frac4c(x_i y_j+y_i x_j+2m z_i z_j).$$

The three required profiles are $(1,0,0,0)$, $(1,c,0,0)$ and
$(1,0,c,0)$. The bound $|A_{ij}|\le21$ gives
$|x_i|,|y_i|\le6$. Since $w(r_i)\le1$, the first equation gives
$|m|\le41$ and $|z_i|\le6$ if $m\ne0$. The implementation allows
$|z_i|\le7$. An ordinary point has no ordinary neighbor with positive
price if and only if its profile is $(1,0,0,0)$. For the forward
implication set $x_i=y_i=0$ in the first equation.

For the matrix $V$ with rows $v_i$ define the symmetric four-by-four
matrix $D$ by its nonzero positions
$D_{11}=1$, $D_{23}=D_{32}=4/c$, $D_{44}=8m/c$. Sylvester's identity
gives the terminal test

$$\det G=28^{25}\det(28I_4+D V^{\mathsf T}V),\qquad
\det(28cI_4+cD V^{\mathsf T}V)=448 k^2 c^4.$$

### Exhaustion in [equality.cpp](equality.cpp)

1. Loop over $c,m$ and all profiles in the indicated box, retaining
   the diagonal identity. A failure of divisibility by $c$ in the
   formula for $H_{ij}$ is given a prohibitive price 78, as is any
   out-of-range $A_{ij}$. A nonzero profile different from the two
   pivots must be able to pay its four indicated edges among
   $o,p,q,i$. No row of that profile is needed if these costs
   already exceed 65.
2. Choose the multiplicities of the two pivot profiles separately.
   Order all other active ordinary profiles by the cost against the
   chosen pivot copies. Ties may be ordered arbitrarily. Choose a
   strictly increasing subsequence of this list and a positive
   multiplicity for each selection. The cost of $u$ copies is $u$
   times the cost against previous selections, because identical
   profiles have zero mutual cost.
3. At every prefix with $h$ active points, try all $g=27,28,29$,
   filling $g-h$ inactive copies. A nonzero ordinary edge limits
   the size of any panel to 28, and the number of inactive points
   to 27. The quantity called peak in the code is a lower bound
   on the maximum number of selected active points in a zero
   neighborhood. If a further $g-h-z_0$ active points are to be
   chosen, each costs at least the current basis cost. Add $dz_0$
   for the inactive-to-exceptional pairs. Minimizing this affine
   expression over $1\le z_0\le\min(27,g-h,28-\mathrm{peak})$
   and over $g$ gives the pruning function floorCost. Its value is
   nondecreasing in the basis cost, which justifies stopping the
   loop when the next basis cost is already too large.
4. Any deficit below the minimum price $d$ at a chosen active point
   must now be paid by exceptional points. These costs are disjoint
   as the active endpoint varies. The remaining exceptional profiles
   are sorted by their cost against the active points and selected
   with replacement. Their mutual costs are included. At a leaf
   every price is tested, as are $2E\ge29d$ and the determinant
   condition for every integer $45\le k\le59$. If all fourth
   coordinates vanish, only $m=0$ is needed.

The arithmetic uses at most 29 selected copies and a price sentinel
of 78. The determinant is evaluated in signed 128-bit integers.
Even an entrywise bound of $10^6$ for the four-by-four matrix gives
$24\cdot10^{24}<2^{127}$ for the expanded expression. All arrays
for trial profiles are checked during insertion. The parameter
boxes and the pruning rules are explicit so that the finite calculation
can be reproduced without any graph labelling package.

## 4. The branch without an ordinary edge

Now $H[O,O]=0$. For $d=0$ the reduced determinant divided by 448
would be $57\cdot49$, which is not a square. For $d=1,2$ let $U$
be the $g$-by-$d$ ordinary-to-exceptional part of $G$. If $d=2$
the rows of $U+3J$ lie on one line through zero. Indeed a nonsingular
two-by-two submatrix would yield a nonsingular four-by-four principal
submatrix of $H$, using its two ordinary row indices and the two
exceptional points.

[profiles.py](profiles.py) tries multisets of these $d$-tuples from
the integer interval $[-19,21]$ with all entries one modulo four.
Reserve one $(-3,\ldots,-3)$ for $o$. Every tuple has total price
at least $d$ and the budget for the sum of the excesses is
$65-gd$. At $d=2$ each further tuple must satisfy the proportionality
condition with the previously selected nonzero directions. Try every
allowed value for the single exceptional pair if it exists.
With $C$ the exceptional block of $G$ the final test uses

$$\det G=28^{g-1}(28+g)
\det\!\left(C-U^{\mathsf T}\frac{(28+g)I_g-J}{28(28+g)}U\right).$$

The five outputs of this branch and all 307 outputs of the preceding
branch are expanded and their full determinants are independently
evaluated by fraction-free elimination with exact divisibility tests.

## 5. Pairing the candidates

Group identical rows of $A$. By symmetry the matrix is constant
on every resulting rectangle. A canonical description consists of
the nonincreasing vector of class sizes and the compressed matrix,
lexicographically minimized over all ties in the sizes. Any permutation
of equal sizes is explicitly tried. Two descriptions agree exactly
when the expanded matrices agree up to simultaneous permutation.

| $k$ | $7k$ | Ordinary edge | No ordinary edge | Reduced Gram types |
|---:|---:|---:|---:|---:|
| 45 | 315 | 144 | 1 | 29 |
| 46 | 322 | 74 | 1 | 15 |
| 47 | 329 | 44 | 1 | 10 |
| 48 | 336 | 30 | 1 | 7 |
| 49 | 343 | 2 | 1 | 2 |
| 50 | 350 | 8 | 0 | 2 |
| 51 | 357 | 5 | 0 | 2 |
| 52 through 59 | | 0 | 0 | 0 |

These are counts of outputs with choices of anchor and coordinates,
followed by counts of reduced Grams. The intermediate counts do not
count sign matrices. Some Grams need not be realizable.

Set $B=X^{\mathsf T}X-28I$. It is similar to $A$ by $AX=XB$ and
nonsingularity, so it has a description in the same list with the
same traces and determinant. For the $j$-th column $v$ of $X$,

$$v^{\mathsf T}A^t v=28(B^t)_{jj}+(B^{t+1})_{jj}.$$

Let $C$ be the reduced matrix for $A$ and $W$ the diagonal matrix of
its class sizes. The sums $u_i$ of entries of $v$ in each class lie in
$[-W_{ii},W_{ii}]$ with the parity of the size. The column product
gives $\sum u_i\equiv1\pmod4$. For $t=1,2$ the left sides are

$$u^{\mathsf T}Cu,\qquad (Cu)^{\mathsf T}W(Cu).$$

For the right sides, if $F$ is the reduced matrix for $B$ with
diagonal matrix $V$ of sizes, then $B^t$ has compressed entries
$F(VF)^{t-1}$. Thus there is one required pair of integers per class
of $B$. Failure for even one such class excludes the directed pair.
The test applies also in reverse, using $X^{\mathsf T}$.

The external program checks the first four moments and the first
five traces. In the numbering of the full log, the only surviving
directed pairs are $(10,24),(21,24),(24,10),(24,21)$. Hence all
have $k=45$. Checking just the trace of the square and the first
two column moments suffices for the same exclusion.

### Finite Lean certificate

[Finite.lean](Finite.lean) pads the 67 reduced matrices and their
multiplicities to size six with zeros. [emit.py](emit.py) greedily
chooses a small list of unattainable moment pairs per type. The
function checked runs through the whole box of sums to prove their
absence. The function summarize computes the trace of the square
and the required pairs for every nonempty class. The aligned table
is checked directly. An all-pairs test then checks both directions
against the lists of forbidden pairs. The Boolean result is an exact
comparison with the indicated four labels. This is the arithmetic
part. The matrix bridge derives the required traces and moments from
`Matches`, and the two concrete sign matrices supply the converse.
The result `Tetra.exact_pairs` is an equivalence between actual
realizability as a pair and membership in the four directed cases.
[Sharp.lean](Sharp.lean) converts between the finite arrays and
`Exact.Sq`, evaluating determinant and rank by a three-column
factorization. Deriving the 67 inputs from every eligible sign matrix
remains outside the finite argument.

## 6. Equality and its inverse construction

After transposing if necessary, the shifted column Gram has type 24.
Write its classes $L,W,T$ with sizes $22,4,3$. All entries are one
except the $W,T$ rectangle and its transpose, which are five. The
shifted row Gram has a distinguished row $D$ such that the other 28
form a panel. The opposite column sums, using the moment equation in
reverse, are as follows. Each row class has just one possible sum
triple. These values can also be checked by using all four moments
in [profiles.py](profiles.py).

| Sums in $L,W,T$ | Multiplicity in type 10 | Multiplicity in type 21 |
|---|---:|---:|
| $(-4,-2,-1)$ | 18 | 21 |
| $(2,-2,-3)$ | 7 | 6 |
| $(-10,-2,1)$ | 3 | 0 |
| $(-16,-2,3)$ | 0 | 1 |
| $(22,-4,3)$ | 1 | 1 |

In particular $D$ consists of plus signs except for four minus signs
on $W$. On each other row exactly one entry in $W$ is positive.
This partitions the 28 rows into four cells. The four columns of
$W$ with $D$ removed are mutually orthogonal, so the sum of each
two cell sizes is 14. Every cell has size seven.

**Recovering an order-28 Hadamard matrix.** Delete $D$ and replace
$W$ with three columns assigning, in any order to the cells, the four
sign triples of product one. These new triples have inner product
three within a cell and minus one across cells. The old four-tuples
had inner products four and zero. Thus every off-diagonal row inner
product drops from one to zero. The resulting square sign matrix
is Hadamard. Distinguish the three new columns. Each retained column
in $L$ has sum $-4$ and each in $T$ sum $-12$ on the 28 rows. Indeed,
its inner products with the four old $W$ columns restricted to these
rows were respectively 2 and 6. The sum of the four restricted
columns is the constant vector $-2$.

**Constructing from a marked triple.** Take a Hadamard matrix of
order 28 with an unordered set of three marked columns. Orient every
row so that the product of the marked entries is one. Assume that
the other columns have absolute sums in $\{4,12\}$. Orient them to
have negative sums. The three marked columns have sums zero because
each is the product of the other two. Parseval gives
$16(25-x)+144x=28^2$, so there are exactly $x=3$ columns of sum
$-12$. Form the four cells of sign triples. They have size seven by
orthogonality and balance. Replace each marked triple by a vector
of length four with a single plus in the cell's position. Append $D$.
The new $W$ block has column inner products zero before $D$ is added.
For any retained column $y$, orthogonality to the three marked columns
makes its four cell sums equal. Thus each of its products with a new
column of $W$ is $-\sum y/2$. Appending $D$ gives the required
1 and 5. This proves the shifted column Gram has type 24 and gives
the stated determinant and rank.

The construction is already normalized. Indeed, the three heavy
columns each have eight plus signs. If $s$ is the row sum on those
columns and $l$ the light-column sum, the identity of the order-28
Gram applied to the ones vector gives $-4l-12s=28$. Hence the new
row sum is $l+s-2=-9-2s\equiv1\pmod4$. All column sums and the
appended row sum are also one modulo four. The heavy columns have
pairwise plus-set intersection one by orthogonality. Their triple
intersection is zero or one, giving exactly the two columns of
multiplicities in the table. The two options occur in the
[Williamson and Paley examples](witnesses.py), respectively. The
script also reads the actual masks of [the Lean panel witness](../Panel26/Hull/Attain.lean)
and checks that after normalization its pair is $(21,24)$.

**Equivalence.** This gives a correspondence between the equality
matrices modulo signed permutations and transpose, and marked
Hadamard matrices modulo signed row and column permutations
preserving the marked subset. In odd order the all-products-positive
representative of any fixed sign orbit is unique. Indeed, a row sign
must equal the product of all column signs, and conversely, leaving
only the simultaneous global reversal, which has trivial action.
The orientation of an equality matrix is forced by the different
counts of shifted row classes, four versus three. Its four-column
set is intrinsic by the class sizes. The distinguished row is the
unique row with the displayed extreme sums. Any change of labels
of the four cells is induced by permuting the three marked columns
and reversing an even number of them. These 24 transformations act
faithfully on the four triples. Conversely, a change of signs on the
original order-28 rows disappears on orienting the marked products,
and any marked-column sign change permutes the four cells after
that orientation. The unmarked columns are oriented by their
nonzero sums. Thus both directions descend to the stated equivalences.
Two Gram pairs do not imply that there are only two sign-matrix
equivalence classes.

## 7. Independent smaller sweep

For $k\ge46$ we have $E\le56$. The Lean panel theorem
[Panel26.sharp](../Panel26/Result.lean) restricts every panel to
size at most 25, as $7k\ge322>320$. Under these stronger assumptions
the [unit-pair argument](independent/README.md) allows $c=\pm1$.
The [smaller C++ sweep](sweep.cpp) uses coordinates scaled so that
the pivots have unit entries and writes the residual term as
$2mzz^{\mathsf T}$ directly in $H$. The scalar identity becomes
$cxy+mz^2=-w(r)$. The code also tries the unnecessary cases $d=3$
and $r=5$, which give no complete profiles. This check and the
independently written [Python implementation](independent/rank4.py)
each enumerate 23,090 terminal records. The driver compares the sorted
records byte for byte, including the reduced determinant of every
record. The full mode then has a fraction-free determinant check
of all 23,090 expanded matrices. This independent comparison pertains
to the smaller sweep. The larger calculation in Sections 1–6 does
not appeal to the panel bound from Lean.


## 8. Further checks and the equality catalogue

A separately developed [wide sweep](independent/WIDE.md) checks the
67 types through the equality threshold as well.
[Marked triples](independent/Marked/README.md) describes the additional
classification input for the full orbit count. Given the known 487
Hadamard classes at order 28, the exact computation gives 819,510
classes when transposition is allowed, or 1,639,020 when only signed
row and column permutations are allowed. The [distance result](independent/Marked/Distance.md)
uses the stricter setting of a fixed ordered Gram pair and normalized
representatives. The [four explicit matrices](independent/Marked/pairs.txt)
witness the minimum inter-class Hamming distance 32 in each family.
These classifications and distances have external proofs.
