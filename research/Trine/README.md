# The rank-three obstruction at order 29

Here the sign matrix has order 29 and has been normalized so all row
and column products are one. Write $A=G-28I$ for the row Gram after
shifting and suppose $|\det X|\ge 2^{28}\cdot315\cdot7^{12}$ and
$\operatorname{rank}_{\mathbb Q} A\le3$. We prove the existence
of a set of 26 rows in which all mutual inner products have absolute
value one. Call such a set of any size a panel. A second application
to the transpose gives the corresponding column-side result.

The [formal proof](Result.lean) argues by contradiction, assuming all
panels have at most 25 members. The endpoint is important. By the
[earlier panel theorem](../Panel26/Result.lean) a panel of size 26
is impossible at the larger Solomon value $2^{28}\cdot320\cdot7^{12}$.
[The sharp theorem](../Tetra/Sharp.lean) removes normalization, identifies
the exact maximum under the rank-three restriction, and gives a witness.

## Determinant versus trace

For a positive sample of size $m+1$ with sum $v+ma$, where $v>a>0$,
a product greater than $va^m$ forces the sum of squares to be less
than $v^2+ma^2$. This is one direction of a classical sharp geometric
mean inequality, see [Burt Rodin](https://arxiv.org/abs/1409.0162).
Here is a proof using the loss
$L(x)=x-a-a(\log x-\log a)$.

The product hypothesis gives $\sum L(x)<L(v)$. Each loss is
nonnegative, so each $x<v$. Let $c=L(v)/(v-a)^2$. For $0<x\le v$,
$L(x)\ge c(x-a)^2$. Indeed the derivative of the difference is
$(x-a)(1-2cx)/x$, and the difference vanishes at $a$ and $v$.
Taking $c_0=1/(2a)$ first gives $L(v)\le c_0(v-a)^2$, so $2ca\le1$.
The indicated signs of the derivative give the claim on all three
intervals. Now sum the inequality and use the fixed sum.

The eigenvalues of $G$ are positive. At order 29 their sum is 841
and their product is $|\det X|^2$. Discard 26 copies of 28. The
three remaining numbers have sum 113 and product at least 32,400.
Apply the preceding inequality with $v=6997/100$ and $a=4303/200$.
Adding back the removed squares gives $\mathrm{tr}(G^2)<26209$.

Write $E=\sum_{i<j}(G_{ij}^2-1)/8$. Because each inner product is
odd, this is an integer and
$\mathrm{tr}(G^2)=25201+16E$. In particular $E\le62$.
The least incident cost $d$ has $29d\le 2E$ and $0\le d\le4$.
Any panel $T$ satisfies $d|T|\le E$, since its internal edges
have zero cost. For $d\ge3$ this gives $|T|\le20$.

## A split integral form

Assume rank at most three. Choose a row $o$ of minimum cost. Put
$r_i=A_{oi}$ and $H=(A-rr^\mathsf{T})/4$. Then $H$ is symmetric
and integral, with even diagonal. The entries $r_i$ are congruent
to one modulo four. The chosen row has cost at most four, so its
individual inner products are in $\{1,-3,5\}$ after shifting the
diagonal. At least $29-d$ entries are one. These indices cannot form
a panel. If $d\le2$ use the assumed bound 25, and otherwise use 20.
Take two such indices $i,j$ with $H_{ij}\ne0$. We have
$H_{ii}=0$. Put $u_p=H_{ip}$.

The fourth-order minor of $A$ on $(o,i,p,a)$ and $(o,i,q,b)$
vanishes, even if some indices coincide. Expanding after the first
pivot gives

$$u_pu_qH_{ab}=u_qu_aH_{pb}+u_pu_bH_{aq}-u_au_bH_{pq}.$$

Divide $u$ by the gcd of its entries to get a primitive vector $x$.
The equation is homogeneous of degree two in $u$, so holds for $x$.
Choose integers $w$ with $x^\mathsf{T}w=1$ by Bézout. Multiplying
by $w_pw_q$ and summing over $p,q$ gives
$H=xy^\mathsf{T}+yx^\mathsf{T}$, where
$y=Hw-\tfrac12(w^\mathsf{T}Hw)x$ is integral because the diagonal
is even.

## The five moments

Define $a=\sum x_i^2$, $b=\sum y_i^2$, $s=\sum r_ix_i$ and
$t=\sum r_iy_i$. The diagonal implies
$m_i=(r_i^2-1)/8=-x_i y_i$. Hence $\sum m_i=d$,
$\sum r_i^2=29+8d$ and $\sum x_iy_i=-d$. The indices on which
$x_i=0$ form a panel. Thus at least four $x_i$ are nonzero and
$a\ge4$. The same gives $b\ge4$. For $d\ge3$ these lower bounds
improve to nine. For each index, integrality and oddness give

$$|r_ix_i|\le x_i^2+2m_i,$$

$$3(|r_ix_i|+|r_iy_i|)\le 2(x_i^2+y_i^2)+1+13m_i.$$

For the first inequality use $(2|x_i|-|r_i|)^2\ge1$. For the second
use $(4(|x_i|+|y_i|)-3|r_i|)^2\ge1$ and $|x_i y_i|=m_i$.
Summing gives $|s|\le a+2d$, $|t|\le b+2d$ and
$3(|s|+|t|)\le2(a+b)+29+13d$.

The identity $A=LK$ with $L=[r,x,y]$ and
$K=[r,4y,4x]^\mathsf{T}$ gives $\mathrm{tr}(A^2)=\mathrm{tr}((KL)^2)$
and $\det G=28^{26}\det(28I_3+KL)$. Expand these two equations to get

$$E=2ab+st+29d+6d^2,$$

$$(q/7)^2=(57+8d)((7-d)^2-ab)+s^2b+t^2a-(14-2d)st.$$

Here $q=|\det X|/(2^{28}7^{12})$. The
[rank divisibility](../Overlap/Steps.lean) and the
[unconditional upper threshold](../Upper29/Result.lean) imply that
$q/7$ belongs to $\{45,46,47,48\}$.

Swap $x,y$ and negate both as necessary to assume $a\le b$ and
$s\ge0$. First $62\ge E\ge(a-2d)(b-2d)+29d-2d^2$. For $d=3,4$
we have $a,b\ge9$ and $29d-2d^2>62$, a contradiction. With
$d\in\{0,1,2\}$, the lower bound is impossible if $a\ge8$.
Thus $4\le a\le7$. If $b\ge32$ put $C=2(a+b)+29+13d$.
Then $C\ge6(a+2d)$, so

$$3|st|\le s(C-3s)\le (a+2d)(C-3(a+2d)).$$

It follows that
$186\ge4(a-d)b+87d+18d^2-(a+2d)(29-a+7d)$, impossible for
the twelve choices of $a,d$. Thus $b\le31$.

[The kernel calculation](Arithmetic.lean) checks $0\le d\le2$,
$4\le a\le7$, $a\le b\le31$, $0\le s\le a+2d$,
$|t|\le b+2d$, $29d\le2E\le124$ and the combined inequality.
[An independent direct loop](arithmetic.py) on these intervals
leaves 753 tuples. None gives $45^2$, $46^2$, $47^2$ or $48^2$.
The loop also computes the three-by-three determinant by a separate
expansion. Its [output](../logs/trine-arithmetic-external.log) is
separate from [Lean's strict build](../logs/final-trine.log).
