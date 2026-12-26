# One side with a strict majority, and the sharp bound for the sum

All statements here concern normalized order-29 sign matrices $X$.
Every row and column has product one. Write
$A=XX^{\mathsf T}-28I$, $B=X^{\mathsf T}X-28I$,
$r=\operatorname{rank}_{\mathbb Q}A$, and let $f,t$ be the
maximum multiplicities of an identical column in $A,B$ respectively.
Assume $|\det X|\ge R=2^{28}\cdot320\cdot7^{12}$. Then $X$ is
invertible and $AX=XB$, so both shifted ranks are equal.

**Computer-assisted theorem.** If $r\le6$ and $\max(f,t)\ge15$,
then $|\det X|=R$, both Grams have the Solomon form, the classes
on each side have sizes $18,4,3,3,1$, and the block sums are those
of [SolomonFrame](../../Types29/Basic.lean). In particular $f=t=18$.

**Consequence.** Always $f+t\le36$, with equality attainable.
Already $f+t\ge35$ implies the conclusion above. Every strict
improvement on the record would have $f+t\le34$. If its shifted
rank were at most six, both $f$ and $t$ would be at most 14.

Indeed, put $s=f+t$. If $s\ge35$ then
$28(s+r)\le868+ft$ by [Overlap.twins](../../Overlap/Main.lean).
Using $4ft\le s^2$ and $(s-35)(77-s)\ge0$ yields $112r\le777<784$.
One side has size at least 18. This last argument is
[formalized](../Sum.lean), as is the deduction of the sharp
bound conditional on a single explicit emptiness statement.
The enumeration and separation that follow are external.
Attainment follows from [Joint.witness](../Result.lean).

## Generation

Transpose if needed so that $f\ge15$. The rank-three theorem
forces $4\le r\le6$. Divisibility and the unconditional upper
bound force $|\det X|=2^{28}q7^{12}$ with $320\le q<343$
integral, exactly as in [Section 1 of the joint proof](../README.md).
No assumption about the other side's multiplicity or the old
archive is used.

Follow Sections 2–3 of that proof with a fixed set $F$ of **15**
equal columns, allowing further copies among the remaining 14.
Replace $46,47,18,11$ in the Schur formulas for the determinant,
successive growth, anchor weight and outside count by $43,44,15,14$.
Thus $V(F)=43\cdot28^{14}$ and the growth factor is at most
$28\cdot44/43$. The one- and two-point calculations at the start
of [check.py](check.py) give the same alphabets as before,
$\{-3,1\}$ at the anchor and $\{-11,-7,-3,1,5,9,13\}$ elsewhere.

The adjacent [small.cpp](small.cpp) and [six.cpp](six.cpp) enumerate
maximum-absolute-determinant bases containing the anchor, then
multisets of their possible profiles. The rank-four and rank-five
code only orders the pivot's upper triangle over permutations
fixing the anchor. At rank six the primary run chooses the largest
strict lower triangle and also tests tied replacements, using
subset sums for the determinant and leaving out the energy bound.
The comparison run uses the smallest strict lower triangle,
Laplace expansion, and the necessary $E\le64$ test during pivot
generation. Both share code. All three ranks canonicalize terminal
groups by decreasing multiplicity, then the sorted signature
described in Section 3, then permutations of residual ties.

| Rank and order | Pivots after the initial tests | Leaves | Distinct keys |
|---|---:|---:|---:|
| 4 | 116 | 1 | 1 |
| 5 | 1,844 | 9,161 | 1,500 |
| 6, largest | 26,094 | 242 | 156 |
| 6, smallest | 26,094 | 234 | 156 |

Both lists of 156 keys agree. [keys.txt](keys.txt) contains the
sorted union in the format of Section 4. Python checks every rank,
every expanded 29-by-29 determinant, and all field restrictions.
The search includes necessary conditions only. No inference of
realizability from the determinant test is made.

For the prefix test on $M=28D+Z_S^{\mathsf T}Z_S$ with $k$ additions
remaining, compare $\operatorname{sgn}(\det D)\det M$ with

$$\left\lceil 28^{p-5}256\cdot320^2|\det D|\,43^k/44^k\right\rceil,$$

where $p=5$ in ranks four and five, $p=6$ in rank six.
This avoids multiplying a large determinant by $44^k$.
The numerator including rounding is bounded above by
$734003200\cdot720\cdot13^6\cdot43^{11}+44^{11}<2^{121}$.
The bound for $|\det M|$ is $720\cdot5265^6<2^{84}$.
In the separate pivot-prefix test, the corresponding bound
including multiplication is $720\cdot54^6\cdot44^{13}<2^{115}$.
The other 64-bit bounds in Section 3 still apply. The primary
passes use signed 128-bit intermediates and undefined-behavior
sanitization.

## A single Gram and the second moments

Of the 1,657 keys, 461 have at most six distinct shifted rows.
For any actual realization of such a key the conclusion already
follows from [Six29.precise](../../Six29/Result.lean).
We exclude the remaining **1,196** without guessing the opposite Gram.

Let $U$ be the indicator matrix of the classes, $C$ their compressed
matrix and $W=U^{\mathsf T}U=\operatorname{diag}(w)$ their sizes.
Then $A=UCU^{\mathsf T}$ and $G=28I+A=XX^{\mathsf T}$. Compute a
symmetric integer matrix $L$ and a nonzero integer $d$ and check
$(28I+CW)L=dC$. Direct multiplication gives

$$28G^{-1}=I-ULU^{\mathsf T}/d.$$

Every column $v$ of $X$ satisfies $v^{\mathsf T}G^{-1}v=1$.
Writing $u=U^{\mathsf T}v$, the following conditions are necessary.

$$u^{\mathsf T}Lu=d,\qquad |u_i|\le w_i,\qquad
u_i\equiv w_i\pmod 2,\qquad \sum_i u_i\equiv1\pmod 4.$$

The last congruence uses the product-one convention. The main
[enumerator](../single.py) tries all but the first coordinate
and solves the remaining integer quadratic exactly, including
zero leading coefficient and constant cases. For the 29 columns
of $X$ we must also have

$$\sum_j u_j u_j^{\mathsf T}=U^{\mathsf T}G U=28W+WCW.$$

Write $z(u)=(1,\operatorname{lower}(uu^{\mathsf T}))$ and
$y=(29,\operatorname{lower}(28W+WCW))$, taking the lower triangle
**including** the diagonal in row order. Thus $y=\sum_j z(u_j)$.

* For 53 keys there is no feasible vector.
* For 1,142 further keys a vector $p$ over $\mathbb F_{31}$
  satisfies $p\cdot z(u)=0$ for every feasible vector and
  $p\cdot y=1$. Such a sum is impossible. The same kind of
  certificate is also included for the 53 empty cases.
* For key 930, counting from zero, $q=324$, rank five and sizes
  $17,5,2,1,1,1,1,1$, an **integer** separator gives
  $\min_u p\cdot z(u)=0$ over all 74 feasible vectors, but
  $p\cdot y=-234$. A linear program suggested this polynomial.
  Its exact integer coefficients are enough to check it.

Altogether there are 14,123 feasible vectors. Each row of
[separators.txt](separators.txt) contains the zero-based key
index, `F31` or `Z`, the number of feasible vectors, and the
coefficients of $p$, starting with the constant term.

## Reproduction

From the project root with Python 3.11+ and GCC supporting C++20
and signed 128-bit arithmetic, run

~~~sh
python3 -B research/Joint/Majority/check.py --sanitize --alternate
python3 -B research/Joint/check_separators.py
~~~

The [first log](../../logs/joint-majority.log) also includes a run
of the one-sided certificate method on the earlier size-18 table.
Use `--table-only` in place of `--sanitize --alternate` to skip
generation. The [second check](../check_separators.py) uses rational
elimination in the opposite order, verifies a dense inverse identity
of size 29, enumerates all sums including the largest coordinate,
and checks the stored polynomials directly. See its
[log](../../logs/joint-separators.log). It independently checks the
exclusions for both lists. Neither check proves list coverage in Lean.
