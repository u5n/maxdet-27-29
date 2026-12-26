# The first Hamming distance between inequivalent equality matrices

## Result

Fix the two normalized Grams of an order-29 equality matrix described in
[the low-rank result](../../README.md), in orientation $(10,24)$ or
$(21,24)$. Work with labelled sign matrices in which every row and column
has product $+1$. A difference is measured by the number of entries
that change.

* Any nonzero distance less than 32 is **28** and comes from swapping
  two rows or two columns within a shifted class.
* The smallest distance between inequivalent matrices is **32**, for
  each of the two pairs of Grams. This holds for H or HT equivalence.
  Each difference at distance 32 has rank eight and consists of eight
  disjoint two-by-two checkerboards.
* At distance 32 the explicit catalogue gives 1,100 active HT classes
  in type 10 and 432 in type 21. Two classes have 42 such labelled
  neighbors each, and the other active classes have 14 each. The
  underlying simple graph on classes has 10,398 edges between distinct
  classes, in 16 nontrivial components.

The lower bound uses the elementary equality description. The two
upper-bound witnesses are given explicitly and can be checked without
the enumeration of bases. The graph counts use that enumeration. This
is a mathematical proof with **external finite calculations**. No Lean
proof is claimed for these distance statements. The condition of fixed
Grams and the choice of product normalization are part of the problem.

## Verification

From the repository root run

~~~sh
python3 -B research/Tetra/independent/Marked/pairs.py
bash research/Tetra/independent/Marked/distance.sh
~~~

The short check reads just the four explicit 29-by-29 matrices in
[pairs.txt](pairs.txt), as well as the verification code. No verification
of catalogue completeness is needed to separate the examples. The
second command also reproduces them from the order-28 data, enumerates
the graph in [graph.txt](graph.txt), checks every reported change of 32
entries and tests reverse multiplicities. See [distance.log](distance.log)
and the [general marked-triple verification](README.md).

## No constant product on four lines

In any 28th-order Hadamard matrix, four rows cannot have constant
pointwise product. Otherwise change signs to make the first of them
all positive and the fourth the product of the next two. The four
cells determined by the next two have size seven by orthogonality.
Orthogonality of a fifth row to the chosen four would give sum zero
on each cell, impossible. This applies also to columns.

Use the notation of [the rank-one argument](Rigidity.md), including
the 28 ordinary rows $O$, the exceptional row $D$, and the column
blocks $L,W,T$. On a normalized order-29 matrix any constant product
of four lines must have sign $+1$, by multiplying all coordinates.

* Four ordinary rows with constant product would have even multiplicity
  in each of the four cells, by the four entries of their product on
  $W$. After recovering the three marked columns from the cells, their
  product would still be constant on the order-28 Hadamard matrix.
  A choice of $D$ with three ordinary rows is impossible because those
  rows have a total of three pluses on $W$.
* For four columns the number from $W$ would have to be even, by
  looking at $D$. If none are in $W$, restriction to $O$ already
  gives a forbidden product. All four from $W$ give product $-1$ on
  $O$. If exactly two are in $W$, their product on $O$ is constant
  on each cell and positive on exactly two cells. Up to a sign it is
  one marked coordinate, hence also the product of the other two
  marked coordinates. This again gives a constant product of four
  distinct columns in the recovered Hadamard matrix.

## A short list of possible support sizes

Let $X,Y$ be two distinct normalized sign matrices with the same two
Grams. Write $A=XX^\mathsf T-28I$, $C=X^\mathsf T X-28I$ and
$F=(X-Y)/2$. The nonzero entries of $F$ are signs and agree with
those of $X$. For a fixed Gram pair the three block sums of every row
are prescribed by [the equality table](Rigidity.md). In particular the
row $D$ is unchanged. Thus $FC=0$ by the block structure of $C$, and
$AF=FC=0$ by applying the Gram identities to $X,Y$. The columns of
$F$ sum to zero on $O$ by $AF=0$. If a row or column of $F$ has
just two entries on its support, they have opposite signs and occur
in the same shifted class on the other side. For rows this follows
from the fixed block sums. For columns use the row $D$ of $AF=0$
in addition to the zero sum.

Let $R,S$ be the changed row and column sets, $r=|R|$, $c=|S|$ and
$d$ the total support size of $F$. For any changed row $i$ put
$t_i=\sum_j F_{ij}^2$. The numbers $t_i$ are even. The identity

$$
FX^\mathsf T+XF^\mathsf T=2FF^\mathsf T
$$

implies $(FX^\mathsf T)_{ij}=0$ for $j$ outside $R$. Since $FC=0$,

$$
28t_i=\sum_{j\in R} (FX^\mathsf T)_{ij}^2\le r t_i^2 .
$$

An identical argument holds on columns by $AF=0$. Summing the
inequality $t_i\ge 28/r$ gives $d\ge28$. If $r=2$ or $c=2$, the
zero sums force rank one. Then [the rank-one result](Rigidity.md)
gives precisely a swap within a shifted class, changing 28 entries.
A single changed row or column is also impossible by the zero sums.

Assume $d\le32$ and $r,c\ge3$. With $t=\min_{i\in R}t_i$,
$28\le rt\le32$. Write $k=t/2$. For a row attaining the minimum,
the $r$ dot products above are all even and bounded in modulus by
$t$. Consequently $7t$ is a sum of $r$ squares with roots bounded
in modulus by $k$. The entire list of possibilities is short.

| $r$ | $t$ | $rk^2-7t$ |
|---:|---:|---:|
| 3 | 10 | 5 |
| 4 | 8 | 8 |
| 5 | 6 | 3 |
| 7 or 8 | 4 | 0 or 4 |
| 14, 15 or 16 | 2 | 0, 1 or 2 |

The first three deficits cannot be sums of terms $k^2-a^2$ for
$0\le a\le k$. For $t=4$ the only possible roots are 0 and 2 in
modulus. Thus every dot product on all 29 rows is 0 or $\pm4$.
The product of the four selected columns would be constant, already
excluded. Therefore $r\in\{14,15,16\}$, and the same holds for $c$.

## The forced eight pairs

Each row of $F$ with two supported entries selects a pair of columns
of $X$ in the same shifted class. Those columns differ on exactly
14 rows, all in $R$ by the vanishing outside $R$ just proved. Call
that set the disagreement set. Two different selected pairs cannot
share one endpoint. Their three columns would be in a single class
with all three pairwise Hamming distances equal to 14, hence the
two disagreement sets would have union of size 21.

For two disjoint selected pairs the half-differences of the respective
columns are orthogonal. Indeed the shifted Gram vanishes on each
difference of two coordinate vectors in the same class. It follows
that the two disagreement sets intersect in an even number of rows.
If $r\le15$, their intersection would have size at least 13 and thus
exactly 14. This would give a constant product of four columns.
Consequently for $r\le15$ all weight-two rows select the very same
pair. There are at least $2r-d/2\ge12$ such rows since all other
changed rows have weight at least four. The two involved columns
would then contain at least 24 changes and each of the other $c-2$
changed columns at least two, exceeding 32.

We conclude $r=16$ and, symmetrically, $c=16$. Hence $d=32$ and all
changed rows and columns have weight two. As the selected pairs are
disjoint or identical, the support is eight two-by-two blocks on
disjoint row and column pairs. Zero row and column sums imply every
block of $F$ is a checkerboard, proving the rank assertion.

## Witnesses at distance 32

The two pairs in [pairs.txt](pairs.txt) have both Grams fixed within
each pair. For a 29-by-29 sign matrix, count the four-row subsets for
which the absolute sum of the pointwise product is 1, and add the
analogous number on columns. This integer is unchanged under signed
permutations and transpose. The script [pairs.py](pairs.py) verifies
the entry counts, products, two Gram equalities, absolute determinants
and the following separating values.

| Orientation | First HT index | Second HT index | First invariant | Second invariant |
|---|---:|---:|---:|---:|
| $(10,24)$ | 191341 | 709987 | 2,412 | 2,480 |
| $(21,24)$ | 191337 | 709965 | 2,620 | 2,654 |

These exhibit distance 32 between **different** HT classes. In
particular the minimum for different H classes is 32 as well. The
[index certificates](pairs-index.log) were obtained by feeding the four
30-line sections of [pairs.txt](pairs.txt) separately to [locate.py](locate.py).
The examples come from base number 100 in the catalogue and mark triples
$(4,6,14)$ and $(4,6,8)$, respectively. Neither the class indices nor
a classification of all bases is needed for the minimum-distance proof.

## The complete graph calculation

Group a distance-32 support into its eight row pairs and eight
corresponding column pairs. Reorder within pairs to make the diagonal
blocks of $F$ all equal to

$$
J_-=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

The two Gram identities imply the following assertions.

* On columns outside the changed set the two rows of each pair coincide.
  The dual statement holds on unchanged rows. For instance this follows
  from the cross block of $F^\mathsf T X+X^\mathsf T F=2 F^\mathsf T F$.
* For two different pair labels $a,b$, the blocks of $X$ satisfy
  $J_-X_{ba}^\mathsf T+X_{ab}J_-=0$ and
  $J_-X_{ab}+X_{ba}^\mathsf T J_-=0$. In the basis $(1,1),(1,-1)$
  both off-diagonal coordinates of $X_{ab}$ therefore vanish.
  Thus each block is constant or a signed checkerboard. If $B_{ab}$
  is 0 on the former and $\pm1$ on the latter, then $B_{ba}=-B_{ab}$.

Consequently simultaneously swapping all eight row pairs and all
eight column pairs is an automorphism of $X$. Both permutations move
16 points. The support uniquely determines this involution since its
eight nonempty components are exactly the eight complete two-by-two
blocks. For a fixed involution one may pair the moving row orbits
with the moving column orbits in any bijection $\sigma$. The necessary
and sufficient conditions to flip the eight blocks are that they be
checkerboards and that the other checkerboard signs be skew after
orienting the chosen blocks positively. Sufficiency follows by
substituting into the same two Gram identities. If $B$ is computed
before choosing the matching, in arbitrary initial pair orientations,
these conditions read

$$
B_{a,\sigma(a)}\ne0,\qquad
B_{a,\sigma(b)}B_{b,\sigma(b)}
+B_{b,\sigma(a)}B_{a,\sigma(a)}=0
\quad(a\ne b).
$$

Reversing the orientation of any one row or column pair leaves this
test unchanged.

### Transport to the 28th-order bases

Use the stabilizer identification in the [marked calculation](README.md).
An involution on the 29th-order matrix as above fixes row $D$ and
12 ordinary rows. Its action on the four cells fixes at least two
cells because each has size seven. Thus on the four positions of $W$
it is either the identity or one transposition. The permutation of
the three marked coordinates is likewise the identity or a single
transposition. Indeed the kernel of the action on the three coordinate
labels is the group of four even sign changes, and its nonidentity
elements swap two pairs of cells. Hence the involution on the recovered
28th-order matrix moves exactly 16 rows and 16 columns. The projection
onto column permutations is faithful after quotienting out simultaneous
global sign reversal.

Conversely take a lifted involution of a 28th-order base with 12 fixed
rows and 12 fixed columns preserving an admissible marked subset.
Normalize at one fixed row and one fixed column to make both positive.
The lifted automorphism is now an ordinary simultaneous permutation,
since these two lines force all signs to cancel. Marked-product
orientation preserves this action. The normalized sums on unmarked
columns are the same on both members of each orbit. A transposition of
two marked coordinates induces one transposition of the cells, and
a fixed triple of individual coordinates fixes all cells. Thus the
induced action on the 29th-order matrix has the required two supports.

On the base, every block between moving row and column pairs is
constant or a checkerboard by invariance under the simultaneous swap.
Each row pair differs in exactly 14 positions, all on moved columns.
It follows that the eight-by-eight matrix $B$ of signed checkerboards
has seven entries of modulus one per row and one zero. In fact
$BB^\mathsf T=7I$ by orthogonality of differences from different
row pairs. The test for $\sigma$ can be applied on the base itself.

To justify the last assertion, each moved pair of unmarked columns
is affected only by orientation signs constant along row or column
pairs. If two marked columns are interchanged, then on any row pair
they are either equal, giving a constant block, or opposite, giving a
checkerboard. In the second case exactly the two interchanged cells
occur on that row pair. Replacing the marked triple by $W$ preserves
the checkerboard sign up to a single choice of orientation of the
interchanged cell pair. In the constant case the interchanged cells
do not occur and the corresponding block of $W$ is constant. This
proves invariance of the matching test. Flipping an eligible block
on the interchanged marked columns just swaps those coordinates in
the two affected rows, which interchanges their two cells. Other
eligible flips leave the two column sums unchanged because each
checkerboard has sum zero in each column. Hence the changed matrix
is recovered by flipping the same eight blocks of the base and
retaining the mark.

### Enumeration details

[near.py](near.py) uses the projected automorphism lists computed by
[mark.cpp](mark.cpp) and independently checked by
[replay.py](replay.py) with [separate.py](separate.py). Sixteen
involutions of 14 bases meet the requirements. It tries the bijections
incrementally, testing a diagonal and all newly complete off-diagonal
conditions at each choice. Exactly 14 matchings pass per involution.
For the resulting 224 changes of a base, the program verifies
Hadamard orthogonality and constructs a signed equivalence to a
catalogued base. Every invariant admissible mark which is the leader
of its orbit is transported via that equivalence. For each of the
21,504 resulting directed moves it checks the actual 29-by-29 Grams,
the distance and the distinctness of its support among moves from
the same start. The matrix helper in [near.py](near.py) orders the two
independent cell bits in reverse order compared with
[representative.py](representative.py). This is the fixed swap of
columns 23 and 24, using zero-based indices, on both matrices of every
comparison. For classes $a,b$ with stabilizer orders $g_a,g_b$
and directed multiplicities $m_{ab},m_{ba}$ it also checks the identity
$m_{ab}g_b=m_{ba}g_a$ implied by counting labelled edges.

| Type | Classes with 14 moves | Classes with 42 moves | Classes with a move inside the class | Edges between distinct classes |
|---|---:|---:|---:|---:|
| 10 | 1,098 | 2 | 52 | 7,462 |
| 21 | 432 | 0 | 32 | 2,936 |

After discarding loops and forgetting multiplicities, type 10 has two
components of size 26, two of size 44 and eight of size 120. Type 21
has one component of size 72 and three of size 120. All other classes
are isolated. In [graph.txt](graph.txt) each line starts with the
source HT index and the type, followed by entries of the form
$y*n$ giving the destination index and number of labelled moves.
Indices use [the exporter's order](representative.py). A loop here
records a different labelled matrix in the same class.
