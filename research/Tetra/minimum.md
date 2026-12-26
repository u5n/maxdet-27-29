# No order-29 sign matrix has shifted rank below three

This short argument is independent of the profile sweeps. It is an
ordinary mathematical proof. Its elementary arithmetic is small enough
to reproduce by hand or with [minimum.py](minimum.py).

Normalize as in [the main note](README.md). Suppose
$A=XX^{\mathsf T}-28I$ has rational rank at most two, allowing $X$
to be singular. Set $E=\sum_{i<j}(A_{ij}^2-1)/8$. All principal
minors of $A$ of size at least three vanish, whence

$$\det(28I+A)=28^{27}(28^2+28\cdot29-8E)=28^{27}(1596-8E).$$

The parenthesis is four modulo eight. In particular $X$ is
nonsingular. From the powers of two and seven on the two sides we
obtain $|\det X|=2^{28}7^{14}t$, with $t$ a positive integer. Thus

$$399-2E=7t^2,\qquad
(t,E)\in\{(1,196),(3,168),(5,112),(7,28)\}.$$

### Row classes

If $A_{ij}=1$, taking a third point $k$ gives
$\det A[i,j,k]=-(A_{ik}-A_{jk})^2$. Hence $i,j$ have identical rows.
The converse follows from the diagonal. The possible entries between
distinct classes are

$$-27,-23,-19,-15,-11,-7,-3,5,9,13,17,21,25.$$

Here the strict bounds use nonsingularity and the residue one modulo
four uses normalization. In any triangle of distinct classes the
edge labels $a,b,c$ satisfy $1+2abc-a^2-b^2-c^2=0$. The only unordered
solution in this list is $(-3,-3,17)$. For a direct check, fixing
$a,b$ requires $(a^2-1)(b^2-1)$ to be a square. The squarefree
parts of $a^2-1$ in the displayed order are
$182,33,10,14,30,3,2,6,5,42,2,110,39$.
If $a=b$, the only nonunit possibility is $2a^2-1=17$ for $a=-3$.
For unequal $a,b$ it suffices to try $(-3,17)$.

With four or more classes every vertex has a neighbor at label 17.
Otherwise three other classes would have mutual labels 17, which
is impossible. Each vertex would therefore have price at least 36,
contrary to $2E\le392$. Three classes of sizes $a,b,c$, with $a,c$
at the two ends of label 17, give $E=b(a+c)+36ac$. We must have
$ac\le5$. If $ac\ge3$ then $4\le a+c\le6$ and $b\ge23$, giving
$E\ge200$. The other cases give 90 or 150, both impossible. A single
class would give $E=0$.

Two classes of sizes $a,29-a$, $1\le a\le14$, with cross label $v$
give $E=a(29-a)(v^2-1)/8$. Testing the four prices gives precisely

| $t$ | Class sizes | $v$ |
|---:|---|---:|
| 7 | 1, 28 | −3 |
| 3 | 1, 28 | −7 |
| 3 | 8, 21 | −3 |

### The opposite side

Put $B=X^{\mathsf T}X-28I$. Since $AX=XB$ and $X$ is nonsingular,
the same description applies to $B$ with the same $t$. The image
of each of $A,B$ is exactly the space of vectors constant on the
two classes. Indeed its compressed matrix has diagonal one and
cross label $v\ne\pm1$. Thus the row sums of $X$ over a fixed column
class are constant on each row class. The transposed statement also
holds.

If either side has a singleton, arrange that it is on the column side.
For the 28-column class let the two row sums be $u,w$, both even.
Taking the squared norm of the sum of these 28 columns gives

$$a u^2+(29-a)w^2=28\cdot56=1568,\qquad a\in\{1,8\}.$$

In both cases $7\mid u$. For $a=1$ the squares $w^2$ for
$|u|=0,14,28$ are respectively $56,49,28$, none the square of an
even integer. For $a=8$ the only possibility is $|u|=14,w=0$.
Then $t=3$ and the product of the sum of these columns with the
singleton must be $28(-7)=-196$, while its magnitude is at most
$8\cdot14=112$.

If both sides have sizes 8 and 21, the $8\times21$ rectangle has
constant row and constant column sums. As 8 and 21 are coprime,
each row sum is divisible by 21 and odd, so the rectangle is
constant. Two rows of this class have inner product at least
$21-8=13$, contradicting their prescribed product one. This
completes the lower bound on the shifted rank. The equality
witnesses of [the main result](README.md) show that three is possible.
