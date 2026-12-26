# Rank-one moves at the order-29 low-rank optimum

## Statement

Let $X$ be a sign matrix from either of the two equality families in
[Section 6 of the low-rank proof](../../README.md). Let $Y$ be any
sign matrix with $\operatorname{rank}(Y-X)=1$. All ranks here are over
$\mathbb Q$. If

$$
Y^\mathsf T Y=X^\mathsf T X
\quad\text{or}\quad
YY^\mathsf T=XX^\mathsf T,
$$

then $Y$ is obtained from $X$ by one elementary move. These moves are a
single row or column negation, a transposition of two rows or columns,
or a transposition with both exchanged lines negated. Conversely, each
of these moves has rank-one difference and preserves at least one Gram.
In particular, such moves cannot change the H class.

More precisely, suppose $X$ has all row and column products positive and
shifted column Gram of type 24. For the condition $Y^\mathsf T Y=X^\mathsf T X$,
the moves are exactly

1. negating one row,
2. swapping two rows, with or without simultaneous negation of the two,
3. swapping two columns in the same shifted column class.

For the condition $YY^\mathsf T=XX^\mathsf T$ the list is obtained by
interchanging rows and columns. In particular, a rank-one difference
preserving both Grams can only interchange two lines of one kind within
one shifted class, without negation.

This is an elementary argument assuming the equality description. It
uses no enumeration of 28th-order Hadamard bases, group actions or
matrices. The accompanying [finite check](rigidity.py) offers an
independent check of the support restrictions by integer arithmetic.
No Lean proof of this note is claimed. The check can be run as
`python3 -B research/Tetra/independent/Marked/rigidity.py` and its
result is retained in [rigidity.log](rigidity.log).

## Data used from the equality description

One can normalize $X$ by signed permutations and transpose. Apply the
same operations to $Y$. These preserve rank of the difference and the
Gram conditions, interchanging the latter under transpose. For notation,
let $X$ now be normalized with the type-24 side on the columns.

Write $O$ for the 28 ordinary rows, and $D$ for the remaining row.
Columns come in three blocks $L,W,T$ of sizes $22,4,3$. The shifted
column Gram (the Gram minus $28I$) has all entries 1 except for the
$W,T$ rectangle and its transpose, where entries are 5. The shifted
row Gram has ones on $O\times O$ and on the diagonal. Let $a_i$ be
the shifted row Gram entry at $(i,D)$ for $i\in O$. Here are all
row classes, their three block sums, and their multiplicities.

| $a_i$ | $L$ | $W$ | $T$ | type 10 | type 21 |
|---:|---:|---:|---:|---:|---:|
| $-3$ | $-4$ | $-2$ | $-1$ | 18 | 21 |
| $1$ | $2$ | $-2$ | $-3$ | 7 | 6 |
| $-7$ | $-10$ | $-2$ | $1$ | 3 | 0 |
| $-11$ | $-16$ | $-2$ | $3$ | 0 | 1 |
| $D$ | $22$ | $-4$ | $3$ | 1 | 1 |

Every ordinary row has one plus in $W$. The column sums over $O$ are
$-4,-14,-12$ in blocks $L,W,T$, respectively. In particular no row
or column of $X$ is constant.

## A divisibility constraint on partial support

To handle both orientations, write $M=X$ or $X^\mathsf T$ and let $N$
be the corresponding orientation of $Y$, so that $M^\mathsf T M=N^\mathsf T N$.
Every entry of $(M-N)/2$ is 0 or a sign. A nonzero rank-one matrix of
this kind factors as $uv^\mathsf T$ with $u,v$ having entries in
$\{0,\pm1\}$, by taking any nonzero column and its multiples. Write
$s=u^\mathsf T u$ and $t=v^\mathsf T v$ for the two support sizes.
Expanding the Gram identity gives

$$
(M^\mathsf T u)v^\mathsf T+v(M^\mathsf T u)^\mathsf T=2s vv^\mathsf T.
$$

A diagonal entry on the support of $v$ and the corresponding row give
$M^\mathsf T u=s v$. Thus $N=(I-2uu^\mathsf T/s)M$. For $s=1,2$ this
is a negation or one of the two signed exchanges. If $s$ is odd then
no entry of $M^\mathsf T u$ can vanish. Consequently all entries of
all supported rows are $u_i v_j$ and these rows are proportional.
Since $M$ is invertible this gives $s=1$. Assume henceforth $s\ge4$
is even.

Put $A=MM^\mathsf T-28I$, $r=Au$ and $h=st-28$. We have

$$
28u+r=s Mv,\qquad r_i=h u_i \quad (u_i\ne0),
\qquad r_i\equiv st\pmod{2s}\quad (u_i=0).
$$

The middle equation uses that $M_{ij}=u_i v_j$ on the changed
rectangle. In any shifted class the $r_i$ are equal. Also every
entry of $Mv$ has parity $t$. Thus two indices $i,j$ in the same
class satisfy

$$
2s\ \mid\ 28(u_i-u_j).
$$

If a class is only partly supported, then $s\mid14$, forcing $s=14$.
If a class has both signs, then $s\mid28$, forcing $s=4,14$ or 28.
Outside these sizes the support is a union of complete classes with
constant sign on each.

## Excluding 4 and 28

For $s=4$ each entry of $M^\mathsf T u$ is 0 or $\pm4$, so the
product of the four selected rows of $M$ must be constant across all
columns. Yet the support is a union of whole classes. On the row side
of $X$, the only way to select four is $D$ and three ordinary rows
in type 10. Across $W$ the three ordinary rows have exactly three
pluses in total, and $D$ has none. The four numbers of pluses cannot
all have the same parity. On the column side of $X$ the only choice
is $W$. Its fourfold product is $-1$ on $O$ and $+1$ on $D$.

For $s=28$ any two changed columns of $M$ would be equal or opposite
on the supported rows, hence have inner product of modulus at least
27. Both Grams have off-diagonal entries of modulus at most 11, so
$t=1$. If the changed column is $j$ and the omitted row is $i$,
then for all $k\ne j$ we obtain
$(M^\mathsf T M)_{jk}=M_{ij}M_{ik}$ by $M^\mathsf T u=s v$.
The Gram entries are all 1 modulo 4, so the right side must be 1.
That makes row $i$ constant, impossible.

## Other even sizes apart from 14

Suppose $s\notin\{4,14,28\}$. On the column side of $X$ the selected
classes cannot include $T$, of odd size. Hence the supported principal
submatrix of $A$ is all ones. On the row side the same is true if
$D$ is omitted. In either case $h u_i$ must be constant on the
support. Either $h=0$ or all signs agree, in which case $h=s$.
Both possibilities imply $s\mid28$, a contradiction.

It remains to treat the row side with $D$ included. By reversing both
$u,v$ we may take $u_D=1$. Put $S=\sum_{i\in O}u_i$. For each selected
ordinary row $i$ and at $D$ we obtain

$$
h u_i=S+a_i,\qquad h=1+\sum_{i\in O}a_i u_i.
$$

Multiplying the first equations by $u_i$ and summing gives
$(s-2)h=S^2-1$. If all selected ordinary signs agree then $|S|=s-1$,
again giving $h=s$. If both signs occur then they lie in different
classes. The two selected $a_i$ values differ by $2h$ in modulus,
and $0\le h\le6$ because $S$ is odd and all $a_i$ lie between
$-11$ and 1.

Because the support consists of whole classes, for type 10 the only
possibilities are $s=1+18+3=22$ and $s=1+18+7=26$. Neither has a
multiple between 28 and 34, contrary to $st=28+h$. For type 21 the
only possibility left is $s=1+6+1=8$. The two ordinary classes have
$a_i=1,-11$, which forces $h=6$, yet $8$ does not divide 34.

## Support 14 on the row side

Use $M=X$. If $D$ belongs to the support then $12h=S^2-1$ and
$|S|\le13$, with $h$ a multiple of 14. The only possibilities are
$h=0, |S|=1$ and $h=14, |S|=13$. In both cases all 13 selected
ordinary rows would have $|a_i|=1$. At most seven such rows exist.

Hence $D$ is omitted and $h u_i=S$ on all selected ordinary indices.
It follows that either the signs balance and $h=0,t=2$, or they
all agree and $h=14,t=3$. In the second case choose their sign
positive. Now $(Xv)_i=2u_i+1$ on all of $O$, and summing gives
$2\cdot14+28=56$. But three signed columns have total sum on $O$
of modulus at most $3\cdot14=42$.

In the balanced case $(Xv)_i=2u_i$ on $O$ and the sum there is
zero. The two changed columns must lie in the same block with
opposite coefficients in $v$, because their sums over $O$ are
negative and distinct between blocks. Then $(Xv)_D=0$ as well.
Thus $Xv=2u$, so $Y=X(I-vv^\mathsf T)$ just swaps these two columns.

## Support 14 on the column side

Use $M=X^\mathsf T$. Let $\ell,w,z$ be the sums of $u$ in $L,W,T$,
and put $S=\ell+w+z$. On these three blocks the vector $r$ has
values $S,S+4z,S+4w$. Some of $L$ is selected. Hence $|h|=|S|\le14$,
and $h$ is a multiple of 14. If $h=-14$, all 14 signs would agree
but $S=h u_i$ for a selected index of $L$ would have the opposite
sign. This leaves $h=0$ or $14$.

If $h=0$ then $S=0$ and every entry of $r$ is a multiple of 28 by
the displayed equations for supported and omitted indices. Because
$|w|\le4$ and $|z|\le3$, we have $w=z=\ell=0$. Hence
$X^\mathsf T v=2u$. The two rows selected by $v$ must cancel in
their $W$ sums, which are $-2$ or $-4$. Thus both are ordinary
and the two coefficients are opposite. Cancellation of their $L$
sums places them in the same ordinary class. The corresponding move
just swaps these rows.

If $h=14$ then all selected signs agree and we take them positive.
Every entry of $r$ is 14 modulo 28. The bounds on $w,z$ force $w=z=0$
as before. Thus $X^\mathsf T v=2u+\mathbf1$, of total sum
$28+29=57$. However $t=3$ and any three signed rows have total
sum of modulus at most $21+15+15=51$. This completes the proof.

## Local degrees and components

Here and below a vertex represents a labelled sign matrix. For the
ordinary positive-product normalization and orientation above, denote
by $e_R,e_C$ the numbers of unordered pairs in the same shifted row
and column class, respectively. We have

$$
e_C=\binom{22}2+\binom42+\binom32=240,\qquad
e_R=\begin{cases}
177&\text{in type 10},\\
225&\text{in type 21}.
\end{cases}
$$

The elementary moves on rows give $29+2\binom{29}2=841$ distinct
neighbors. They are distinct because $X$ is invertible. No row
move can also be a column move. A row move changes at most two rows,
but a nontrivial column move changes at least $(29-11)/2=9$ rows.
For a signed row exchange to preserve the row Gram its negations
must be absent, since the nonzero off-diagonal entries all equal
1 modulo 4. A row negation cannot preserve it either. A plain exchange
preserves the row Gram exactly when the two shifted rows are equal.
The same statements hold on columns.

| Required invariance | Type 10 | Type 21 |
|---|---:|---:|
| Column Gram fixed | 1,081 | 1,081 |
| Row Gram fixed | 1,018 | 1,066 |
| Both Grams fixed | 417 | 465 |
| At least one Gram fixed | 1,682 | 1,682 |

The connected components for the last rule are precisely the H classes.
Indeed all elementary signed exchanges and negations are allowed, and
the theorem precludes reaching a different H class.

With **both** Grams fixed and products normalized, the components
are the orbits under independent permutations within the seven
classes (four row classes and three column classes). In the specified
orientation each is exactly one HT class intersected with these
fixed-Gram conditions. To see this, first note that transpose cannot
match the two different class counts. Signed permutations between
normalized matrices reduce to plain permutations by odd-order
uniqueness of the product normalization. Any permutations preserving
the two Grams must preserve the partition into equal shifted rows
or columns. On the column side and for type 10 on the row side,
the sizes distinguish the parts. For type 21, the exceptional row
$D$ is distinguished from the other singleton by its products with
the size-21 class. Thus no whole classes can be exchanged.

Consequently each fixed pair of Grams has, among product-normalized
matrices, 771,410 components for type 10 or 48,100 for type 21 by the
[marked enumeration](README.md). If the corresponding stabilizer has
order $g$, then the component has size

$$
\frac{\prod_a n_a!\,\prod_b m_b!}{g},
$$

where $n_a,m_b$ are the row and column class sizes. Every component
has diameter at most
$\sum_a(n_a-1)+\sum_b(m_b-1)=51$. Each of the 817,372 classes with
trivial stabilizer attains 51. In those components every vertex has
a unique description by the seven within-class permutations relative
to a fixed start. A full cycle in each nontrivial part requires the
displayed number of transpositions, since each transposition changes
the number of cycles by one.

The rigidity statement pertains to rank-one differences preserving
at least one Gram. Higher rank moves or moves preserving only the
determinant are outside its scope.
