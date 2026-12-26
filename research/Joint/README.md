# The sharp joint multiplicity at order 29

Let $X$ be a $29\times29$ sign matrix normalized so that every row
and column has product one. Put $A=XX^{\mathsf T}-28I$ and
$B=X^{\mathsf T}X-28I$. For any matrix $C$ let $m(C)$ be the largest
multiplicity of an identical column. Set $R=2^{28}\cdot320\cdot7^{12}$.

**Computer-assisted result.** At $|\det X|\ge R$ one has

$$\min\{m(A),m(B)\}\le 18.$$

Equality holds exactly for the Solomon Gram pair. In that case
$|\det X|=R$, both multiplicities equal 18, and both class partitions
are $18,4,3,3,1$. Equivalently, the maximum determinant subject to
$m(A),m(B)\ge18$ is $R$, with this Gram pair at equality. Every
strict improvement has one side of multiplicity at most 17. The
statement allows different sign matrices realizing the same Grams.

The formal and external parts are distinguished below. The proof
needs no input from the 1,062,989-entry archive. The numerical
maximum $R$ in this restricted class agrees with the computational
claim for the unrestricted problem. No priority claim is made.

## 1. The reduction

Take 18 equal columns on each side. The joint inequality of
[Overlap](../Overlap/Main.lean) gives

$$28(18+18+\operatorname{rank}A)\le 868+18^2,$$

so the rational rank is at most six. At $R$ or above, the
[rank-three theorem](../Tetra/Sharp.lean) forces rank at least four.
Since $X$ is nonsingular and $AX=XB$, the ranks agree on both sides.

The expansion by principal minors in [Divisibility.lean](../Overlap/Divisibility.lean)
gives $28^{23}\mid (\det X)^2$. Together with $2^{28}\mid\det X$
and [Upper29.global](../Upper29/Result.lean), this gives exactly
the following list of possibilities to test.

$$|\det X|=2^{28}q7^{12},\qquad 320\le q<343,\qquad q\in\mathbb Z.$$

We also have $E=\sum_{i<j}(A_{ij}^2-1)/8\le64$ by
[Energy.budget29](../Energy/Result.lean). The **external** enumeration
in Sections 2–4 uses these reductions on both sides.

## 2. One-sided alphabet and determinant test

Fix $F$ of size 18 on which the columns of $A$ are equal. Because
$A$ is symmetric with diagonal one, all entries of $A[F,F]$ are one.
Let $G=28I+A$ and $V(S)=\det G[S,S]$. Then $V(F)=46\cdot28^{17}$.
An outside vertex with cross value $x$ contributes the factor
$29-18x^2/46$ to $V(F)$. The diagonal Schur bound on any later
extension is at most $29-18/46=28\cdot47/46$. Thus a prefix
$S\supseteq F$ with $k$ points yet to add must satisfy

$$V(S)(28\cdot47/46)^k\ge R^2.$$

Trying each odd inner product congruent to one modulo four from
$-27$ through 29 gives $x\in\{-3,1\}$. If two vertices have cross
values $x,y$ and mutual value $z$, their two-point factor is

$$(29-18x^2/46)(29-18y^2/46)-(z-18xy/46)^2.$$

Applying the same inequality with nine vertices left gives
$z\in\{-11,-7,-3,1,5,9,13\}$. The integer calculations are at the
start of [verify.py](verify.py).

Write $r=\operatorname{rank} A$. Complete the column at an anchor
in $F$ to a basis of $r$ columns and let $D$ be the corresponding
principal submatrix. It is invertible. Indeed, any vector in the
kernel of $D$ gives a linear combination of the basis columns
which vanishes on the corresponding rows. Those rows span the row
space by symmetry, so this combination vanishes everywhere.
Write $Z$ for the matrix of the chosen columns. Then

$$A=ZD^{-1}Z^{\mathsf T}.$$

For a profile $v$, the transpose of a row of $Z$, this gives
$v^{\mathsf T}D^{-1}v=1$. Every chosen basis has the anchor profile
repeated at least 18 times. The other $r-1$ basis profiles are
also prescribed, one for each remaining row of $D$.

Choose $D$ to maximize $|\det D|$ with the anchor included.
For every other profile $v$, put $b=D^{-1}v$. Replacing basis
index $j>0$ by this row and column changes the determinant of $D$
to $b_j^2\det D$ by congruence. Consequently $|b_j|\le1$ for
$j>0$. In rank six we break ties by the least strict lower
triangle, read row by row. If $|b_j|=1$, every ordering of the
corresponding replacement must have word at least this large.
Reversing this convention in a second pass is a useful check.

For a prefix containing the basis, form $M=28D+Z_S^{\mathsf T}Z_S$.
Let $p=5$ for $r=4,5$ and $p=6$ for $r=6$. In rank four use a fifth
unit coordinate on the diagonal of $D$ and zero in every profile
there. Sylvester's determinant identity gives

$$V(S)=28^{|S|-p}\frac{\det M}{\det D}.$$

If $k=29-|S|$, test
$47^k\det M/\det D\ge 46^k\cdot 28^{p-5}\cdot256\cdot320^2$.
At a leaf require
$\det M=28^{p-5}\cdot256\cdot q^2\det D$.
The sign of $\det D$ is taken into account throughout.

## 3. Generation and cross-checks

[small.cpp](small.cpp) tries every pivot word in ranks four and
five, eliminating duplicates by permutations fixing the anchor.
[six.cpp](six.cpp) builds the five other basis vertices successively.
At each stage it applies the budget and the determinant condition
of Section 2. To see the latter without an inverse, compress $F$ to
one representative with weight 18, giving $D_c$ for the shifted
pivot after $c$ additions. Its determinant factor, before multiplication
by $28^{17}$, is

$$\det(28I+D_c\operatorname{diag}(18,1,\ldots,1)).$$

Pad with diagonal 28 to size six and use the preceding prefix
test with $k=11-c$. Also compare two vertices $a<b$ in the current
basis on their edges to vertices $0,\ldots,a-1$. The first vector
must be lexicographically no larger than the second, as otherwise
interchanging $a,b$ would improve the pivot word. All permutations
of a finished basis are checked.

The profile pool uses the stated alphabets, the diagonal equation,
the pivot replacement test and the one-step determinant bound from
the initial basis. For rank six the diagonal equation is evaluated
as a quadratic in the last letter, trying all seven values. Select
a multiset of the remaining $k$ profiles by a nondecreasing index
sequence. Test the cross entries against previous selections using
$v^{\mathsf T}D^{-1}w$, including divisibility, the residue class and
the alphabet. Each step adds $vv^{\mathsf T}$ to $M$. At the end
group equal profiles, which correspond exactly to equal shifted rows
by the basis identity. Order the groups by decreasing size. In rank
six additionally sort tied groups by the sorted list of pairs of
negative multiplicity and mutual entry against all groups. Enumerate
all remaining ties. This gives the following counts.

| Rank | Initial pivots passing tests | Terminal choices | Compressed Grams |
|---:|---:|---:|---:|
| 4 | 88 | 1 | 1 |
| 5 | 1,258 | 6,239 | 1,126 |
| 6 | 15,848 | 217 | 145 |

The alternate rank-six pass uses the largest pivot word, drops the
energy test and computes six-by-six determinants by subset sums.
It gives 226 terminal choices and the same 145 compressed keys.
The two passes share code and are cross-checks of the changed
steps. Neither is a Lean certificate.

In the C++ searches the entries of $M$ have magnitude at most
$28\cdot13+29\cdot13^2=5265$. Four-by-four cofactors of $M$ fit in
64 signed bits since $24\cdot5265^4<2^{63}$. Larger determinants and
the prefix comparisons use signed 128-bit integers. For $p=5$ use
$120\cdot5265^5\cdot47^8<2^{127}$ and for $p=6$ use
$720\cdot5265^6\cdot47^6<2^{127}$. The separate pivot prefix matrix
has entries at most 54 in absolute value and uses at most $47^{10}$.
The pivot determinant is at most $720\cdot13^6$, and each entry
of its adjugate at most $120\cdot13^5$. Thus the inner products
involving this adjugate also fit in signed 64 bits. Both primary
searches are run with undefined-behavior sanitization.

## 4. Pair test

[The stored table](keys.txt) has one line per compressed Gram.
The fields are $q$, rank, number of classes, the class sizes and
the strict lower triangle of the shifted matrix in row order.
[verify.py](verify.py) recomputes every rank and every **expanded**
29-by-29 determinant by integer elimination, then groups the 1,272
candidates by $q$, rank and the first five traces. There are 416
keys and 7,952 ordered pairs left. Equal traces are necessary by
similarity. No sufficiency of this test is used.

For a column $v$ of $X$ in class $j$ of the opposite Gram,
$v^{\mathsf T} A^i v=28(B^i)_{jj}+(B^{i+1})_{jj}$, identifying
$j$ with any representative. Write $C$ for compressed $A$ and
$W$ for the diagonal matrix of multiplicities. The column sums $u$
over the classes have the indicated parity and magnitude bounds
and $\sum u_l\equiv1\pmod4$. The first two required numbers are

$$u^{\mathsf T}Cu,\qquad (Cu)^{\mathsf T} W(Cu).$$

The Python loop enumerates all such sum vectors, 2,801,978 after
the product condition. An ordered pair passes if every class on
the second side has its two required numbers attained by a sum
vector on the first. Only one ordered pair passes, and its reverse
also passes. Both sides have $q=320$ and the same five classes
with sizes $18,4,3,3,1$. The strict lower triangle is
$(1,1,1,1,1,5,1,-3,1,1)$, exactly the
[Solomon model](../Types29/Basic.lean). [Six29.precise](../Six29/Result.lean)
then gives the block sums as well. Its witness shows attainment.
This closes the computer-assisted proof.

## Reproduction

Use Python 3.11 or later and a C++20 compiler with signed 128-bit
integers, for example GCC. From the project root run

~~~sh
python3 -B research/Joint/verify.py --sanitize --alternate
~~~

The [log](../logs/joint-external.log) records the primary sweeps,
cross-check and final test. The shorter command
`python3 -B research/Joint/verify.py --table-only` skips generation
and only rechecks the stated list, alphabets and pairing.

## 5. A sharper sum and an independent one-sided obstruction

The [majority argument](Majority/README.md) improves the conclusion.
With the same assumptions, the **sum** of the two maximum
multiplicities is at most 36. A sum of 35 or more forces the
Solomon pair. This stronger form follows by testing only one Gram
matrix at a time. Even without the sum condition, a rank of at
most six and a multiplicity of at least 15 on just one side suffice.

[Result.lean](Result.lean) proves the rank and discrete reduction
for two classes of size 18, the existence statement and an
explicit dichotomy. [Sum.lean](Sum.lean) proves the rank reduction
for combined size 35. The stronger sum assertion in
`Joint.sharp_if_empty` has one explicit premise, `Joint.Empty`.
It is discharged by an external argument here. It remains open as
a Lean goal. See the [build](../logs/joint-sum.log).

For an independent test of the size-18 table, [single.py](single.py)
uses the same inverse-form certificates as the majority argument.
Of 1,272 keys, 352 have at most six classes. For 53 there is no
eligible column sum vector. The other 867 admit a modular separator,
with 8,258 eligible vectors between them. The stored file
[separators.txt](separators.txt) omits the `F31` label, since all
of these certificates are modular.

~~~sh
python3 -B research/Joint/single.py
python3 -B research/Joint/check_separators.py
~~~

The second command directly reads both sets of certificates and
checks all coordinates of both inverse identities in expanded
order 29. It enumerates the full boxes of sums without solving a
quadratic for any coordinate. Its scope is the listed exclusions,
not generation.

## 6. What is unconditional in Lean

[Universal.lean](Universal.lean) gives the rigorous upper bound
**40** on the sum at the record under normalization. Equality
requires both class sizes between 18 and 22. If a class has at
least 21 members, [the pivot bound](../Order29/Residual.lean)
forces rank at least five and opposite size at most 19. Multiplying
the two size inequalities with the endpoints 19 and 17 gives the
sum bound and its endpoint refinement. This uses none of the
external tables. A sum of at least 35 already forces rank at most
six and the discrete list from Section 1 at the threshold. A sum
of at least 38 forces rank at most five. See the
[direct build](../logs/joint-universal.log) and
[extra replay](../logs/joint-replay.log).

## 7. The divisibility question without the full optimum

[Divisibility.lean](Divisibility.lean) has no low-rank hypothesis.
Suppose a maximum $g(29)$ were divisible by $7^{13}$. The witness
and the verified strict threshold force $g(29)=q7^{13}$ with
$q\in\{46,47,48\}$. For each $q\ge46$ the equivalence
`Joint.multiple_search` identifies attainment precisely with
membership in that three-element list and a concrete oriented
residual search at this value. In addition to
[Order29.Residual](../Order29/Residual.lean), it records
$E\le64$, shifted rank at least four and the joint bound of 40.

`Joint.nondivisible_iff` allows a target to be attained if another
matrix has greater absolute determinant. The simpler
`Joint.nondivisible_if_empty` asks for all three searches to be empty.
These are reductions. We have not shown that any of the three
searches is empty or that the unrestricted maximum fails
divisibility. The exact valuation 12 would also require divisibility
by $7^{12}$. See [the build](../logs/joint-divisibility.log)
and [the replay](../logs/joint-divisibility-replay.log).
