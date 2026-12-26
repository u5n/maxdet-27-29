# A class of size 21 and four-dimensional pivots

Let $X$ have order 29, entries ±1, and all row and column products one.
Set $G=XX^\mathsf{T}$ and $A=G-28I$. Assume the Solomon threshold
$|\det X|\ge R=2^{28}\cdot320\cdot7^{12}$. Use `Exact.Fibre.Class`
for a subset on which the columns of $A$ are equal. Such a class
automatically has $A_{ij}=1$ internally.

The main target of this folder is `Pivot.large_rank` in
[Order29/Residual.lean](../Order29/Residual.lean). A class of size at
least 21 forces rank at least five over ℚ. The paired consequences use
[Overlap](../Overlap/Main.lean). In particular two classes this large
cannot occur on opposite sides of the same normalized matrix.

## Reduction

Assume rank at most four. By [the arithmetic restriction](../Overlap/Steps.lean),
$|\det X|=2^{28}q7^{12}$ with $q\in\{322,329,336\}$. The divisibility
bound excludes ranks below three. These three possible values are
strict improvements, so [Six29](../Six29/Result.lean) requires at least
seven distinct shifted rows on each side.

Choose a 21-set $P$ in the class and $o\in P$. Write $V(S)$ for the
principal determinant of $G$ on $S$. Then
$V(P)=49\cdot28^{20}$. For $i\notin P$, write $v_i=A_{oi}$. We have

$$7 V(P+i)=V(P)(203-3v_i^2).$$

Consequently the ratio is at most $200/7$. The monotonicity of Schur
complements gives the same bound for any larger prefix. Every set
$S\supseteq P$ must satisfy

$$R^2 7^{29-|S|}\le V(S)200^{29-|S|}.$$

The single-row equation forces $v_i\in\{1,-3\}$. A two-row version,
proved via Jacobi, restricts the other off-diagonal values to
$-11,-7,-3,1,5,9,13$.

## Why a small search suffices

Choose independent spanning columns including $o$. Let $Z$ be those
columns and $D$ the corresponding principal submatrix of $A$. A
rational matrix $B$ satisfies $A=ZB$ and $DB=Z^\mathsf{T}$. Full
column rank implies $D$ is nonsingular even when it is indefinite.
Rank three is padded to four by a dummy identity coordinate of $D$
and zeros in the other factors. For a row $y^\mathsf{T}$ of $Z$ the
corresponding column $b$ of $B$ satisfies $Db=y$ and $y^\mathsf{T}b=1$.
Therefore $\det(D-yy^\mathsf{T})=0$.

With $M_S=28D+Z_S^\mathsf{T}Z_S$, Sylvester's identity gives

$$28^4\det(D)V(S)=28^{|S|}\det(M_S).$$

Only a four-by-four matrix must be maintained. Adding a row adds
$yy^\mathsf{T}$ to that matrix. The initial index set contains $P$
and the selected pivot indices. Every remaining profile must satisfy
both the singularity test and the necessary one-row threshold on that
fixed initial set. Choosing the earliest remaining profile in the list
allows the proof to search a suffix inclusive of the chosen item. Thus
two identical profiles can both be selected.

At the last stage the determinant must equal
$448(q/7)^2\det D$. The certified search verifies that every such leaf
has at most six distinct profiles. The identity $A=ZB$ transfers this
bound to shifted rows, contradicting the seven-row lower bound.

## Files

[Bridge.lean](Bridge.lean) proves the reductions, rational factorization,
integer determinant equations, sufficiency of the search and treatment
of a repeated profile. [Kernel.lean](Kernel.lean) contains the scalar
test. The 54 [Scan](Scan) files and [Checked.lean](Checked.lean)
perform the finite verification. See [the regeneration driver](../regenerate_compression.py)
for an external check of the emitted text. The auxiliary C++ program
only guides the division of work.
