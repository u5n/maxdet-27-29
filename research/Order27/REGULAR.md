# Order 27, inverse sums and the obstruction to a regular Gram

**Scope.** This note contains an ordinary mathematical argument with an exact finite Python check. The new argument has not been verified in Lean. It stands separately from the compiled results in this directory. The script [regular_check.py](regular_check.py) uses only the Python standard library, integer elimination and rational arithmetic. Its [log](logs/regular-check.log) contains the terminal counts and determinant values. No Lean theorem invokes the script. No coverage of the original archive is assumed.

Write $e$ for the all-ones vector, $J=ee^T$, $R=198087192576$, and $D(G)=\det G/4^{26}$. An order-27 arithmetic relaxation is a positive definite symmetric integral matrix with diagonal 27 and off-diagonal entries congruent to $-1$ modulo 4. Call it high if $D(G)\ge R^2$. A sign matrix is normalized if every row and column product is $+1$. Its row and column Grams are arithmetic relaxations whenever it is invertible. A sign vector has all entries in $\{1,-1\}$.

## Conclusions and dependencies

The following are the claims of this note.

1. Every high arithmetic relaxation satisfies $e^TG^{-1}e>27/25$. If $e^TG^{-1}e\ge3$, deleting a single row and the corresponding column makes it clustered.
2. For either Gram of a normalized sign matrix with $|\det X|\ge2^{26}R$,
   $$
   27/25<e^TG^{-1}e<3.
   $$
   For arbitrary sign matrices at that threshold, neither $X$ nor $X^T$ maps any sign vector to a vector of constant absolute coordinates.
3. **Neither Gram of any sign matrix at that threshold can have a sign eigenvector.** This applies separately to the two orientations. No transitivity assumption is needed. A normalized Gram with constant row sums would have row sum 17. The argument below rules it out by a weighted graph reduction.

We use two inputs already established in Lean. By [High.entries](Correction.lean) and [High.at_most_one](OneException.lean), a high relaxation has alphabet $-5,-1,3,7$ off the diagonal, with at most one unordered exceptional pair $-5$ or $7$. By [Four.deletion_iff](Deletion.lean), if one normalized Gram at the threshold is clustered after deleting one index, both Grams are simultaneous row and column permutations of the $6+7+7+7$ target. Here clustered means all off-diagonal entries are $-1$ or 3 and the 3-graph is a disjoint union of cliques. Isolated vertices are allowed.

## 1. A path of inverse forms

Put
$$
q_B(v)=v^TB^{-1}v,\quad
M=\frac{G+J-24I}{4},\quad A=6I+M,\quad s=q_A(e),\quad H(x)=I+xM .
$$
The matrix $M$ has diagonal 1. Its entries are in $\{-1,0,1,2\}$, with at most one unordered pair outside $\{0,1\}$. Rank-one inversion and the determinant lemma give
$$
s=\frac{4q_G(e)}{1+q_G(e)},\qquad
D(G)=6^{27}(4-s)\det H(1/6).
$$
In particular $s<4$. Both $H(0)=I$ and $H(1/6)=A/6$ are positive definite, so the whole segment is positive definite.

For $0\le x\le1/6$, put $z_d=(1+xd)^{-1}$ and $u_d=(6+d)^{-1}$. Define
$$
m_i=Me_i,\qquad d_i=m_i^Tm_i,\qquad r_i=e^Tm_i,\qquad c_i=m_i^TMm_i .
$$
Then $1\le d_i\le30$ and $d_i\ge r_i$. Differentiating the log determinant gives
$$
\frac{d}{dx}\log\det H(x)
=27-x\sum_i q_{H(x)}(m_i)
\le T(x):=\sum_i\left[z_{d_i}+x^2z_{d_i}^2(c_i-d_i^2)\right].
$$
For the inequality, apply $q_B(v)\ge2v^Tw-w^TBw$ with $w=z_{d_i}m_i$. This variational inequality follows by completing the square.

A second test, this time on $A$ at the vector with coordinates $u_i=u_{d_i}$, gives
$$
2\Delta:=2\left(s-\sum_i u_i\right)\ge
\sum_{i,j}P_{ij},\qquad
P_{ij}=M_{ij}^2(u_i^2+u_j^2)-2M_{ij}u_i u_j\ge0 .
$$
Indeed $\sum_i(6+d_i)u_i^2=\sum_i u_i$, and each $P_{ij}$ is nonnegative since $M_{ij}$ is an integer.

### Controlling a double edge

If all entries of $M$ are $0,1,-1$, then $c_i\le d_i^2$ by comparing each ordered summand. We will use the following estimate in either case, with $g=324/(1+12x)$.
$$
\sum_i z_{d_i}^2(c_i-d_i^2)\le2g\Delta .
$$

Suppose $M_{ab}=M_{ba}=2$. All other entries lie in $\{0,1\}$. We have
$$
c_i\le r_i^2+2M_{ai}M_{bi},\qquad d_j=r_j+2\quad(j=a,b).
$$
For $0\le d,f\le30$,
$$
z_d^2\le4z_f^2+g(u_d-u_f)^2 .
$$
To see this, write $z_d-z_f=L(u_d-u_f)$ where
$$
L=x\frac{6+d}{1+xd}\frac{6+f}{1+xf}
\le x\left(\frac{36}{1+30x}\right)^2 .
$$
The last expression has maximum $54/5$ at $1/30$. For $x\ge1/12$ it is at most its value at $1/12$, which is below 9. Meanwhile $g\ge162$ for $x\le1/12$ and $g\ge108$ throughout. Hence $4L^2/3\le g$, and the claimed bound follows from $(a+b)^2\le4a^2+4b^2/3$.

For each $i$ we now have
$$
2M_{ai}M_{bi}z_{d_i}^2\le
4M_{ai}z_{d_a}^2+4M_{bi}z_{d_b}^2+g(P_{ia}+P_{ib}).
$$
At $i=a,b$ this follows directly from the diagonal. Otherwise the only nonzero case on the left has $M_{ai}=M_{bi}=1$, where we add the last scalar inequality for $f=d_a,d_b$. Summing gives endpoint terms $4r_j z_{d_j}^2$ for $j=a,b$. These terms are covered by $(d_j^2-r_j^2)z_{d_j}^2$ at those same indices, and the remaining price terms are at most $2g\Delta$. This proves the estimate.

### Tangent comparison

For $c=3$ or $7$ set
$$
\begin{aligned}
s_c&=27/(6+c),&
\beta_c&=x(6+c)^2 z_c^2,\\
\ell_c&=\frac{x(1-6x)z_c^2}{1+30x},&
\alpha_c&=\frac{36x^2(6+c)^2z_c^2}{1+30x},\\
E_c&=\sum_i(d_i-c)+(6+c)^2(s-s_c).
\end{aligned}
$$
Here $\beta_c=\alpha_c+(6+c)^2\ell_c$ and $\alpha_c\ge2gx^2$ since $(6+c)z_c\ge6$ and $2(1+12x)\ge1+30x$. The scalar tangent estimate is the identity
$$
z_c+\alpha_c(u_d-u_c)-\ell_c(d-c)-z_d
=\frac{x^2(1-6x)(d-c)^2(30-d)}
{(1+cx)^2(1+30x)(6+d)(1+dx)}\ge0.
$$
In this identity the subscript of $u$ denotes a degree. Summing, the unused term $\alpha_c\Delta$ covers any positive contribution from the cubic errors. Thus
$$
T(x)\le27z_c+\beta_c(s-s_c)-\ell_c E_c.
$$
Moreover
$$
E_c\ \ge\ \sum_i\frac{(d_i-c)^2}{6+d_i},\qquad
E_c\ \ge\ \sum_i(d_i-r_i).
$$
The first follows on substituting $s=\sum_i u_{d_i}+\Delta$, the second by testing $q_A(e)$ on the constant vector $u_c e$.

We use $\int$ for integration from 0 to $1/6$. For $c=3$, assume no single deletion is clustered. If there is an exceptional pair then $E_3\ge4$ and the loss from the first two terms is at least $f(x)=4\ell_3$. Otherwise $M$ has entries 0 and 1 and the cubic errors are nonpositive. An induced two-edge path centered at $i$ gives $d_i^2-c_i\ge2$, as both ordered pairs of endpoints are missing from its closed neighborhood. There must be two distinct such centers, since otherwise deleting a common center leaves no induced two-edge path and hence a union of cliques. We may then take $f(x)$ to be the sum over two such centers of
$$
\ell_3\frac{(d_i-3)^2}{6+d_i}+2x^2z_{d_i}^2 .
$$

All the required integral estimates follow from elementary convexity. The product $z_3^2z_{30}$ is log convex. With weight $x(1-6x)$ its barycenter is $1/12$ and its weighted integral is at least $32/(175\cdot216)$. With weight $x^2$ the barycenter is $1/8$, giving $\int 2x^2z_d^2\ge128/(648(8+d)^2)$. For $d=1,\ldots,30$ the smallest resulting one-center cost is $929/637875$, attained at $d=4$. In particular,
$$
\int f\ \ge\ \min\left\{\frac{128}{175\cdot216},\frac{1858}{637875}\right\}
>\frac{531441}{529984}-1.
$$
The chord bound $z_3^2\le1-10x/3$ gives $\int\beta_3<1$. Jensen's inequality with weight $x$ and barycenter $1/9$ gives $\int\beta_7\ge(169/72)(9/16)^2>13/25$.

### Inverse-sum interval

Let $B_c=6^{27}(1+c/6)^{27/c}(4-s_c)/R^2$. Integrate the tangent comparison and use $\log(1-y)\le-y$ for $y<1$. This yields
$$
\log\frac{D(G)}{R^2}
\le\log B_c+
\left(\int\beta_c-\frac1{4-s_c}\right)(s-s_c)-\int f,
$$
with $f=0$ for $c=7$ and the stated loss for $c=3$ under the nondeletion hypothesis.

If $s\le s_7=27/13$, the right side for $c=7$ is negative because $B_7^7<1$ and the coefficient of $s-s_7$ is positive. If $s\ge s_3=3$ and no single deletion clusters, the right side for $c=3$ is again negative because $B_3=531441/529984$ and $\log B_3\le B_3-1<\int f$. Both contradict the high determinant cutoff. Since $s=4q_G(e)/(1+q_G(e))$, we have proved claim 1.

For a normalized sign Gram the single-deletion classification leaves the target alone in the exceptional branch $q_G(e)\ge3$. The target is $24I+4\operatorname{diag}(J_6,J_7,J_7,J_7)-J$. The solution of $Gv=e$ has entry $13/294$ on the 6-block and $2/49$ elsewhere, giving $q_G(e)=55/49<3$. Hence in all cases
$$
27/25<q_G(e)<3.
$$

### Signs, symmetry, and replacement determinants

If $Xv$ has constant absolute value $t$ for a sign vector $v$, switch columns and rows to make a matrix $Z$ with row sums $t$. Every row product of $Z$ is the same. Multiplying each column by its own product now normalizes both sets of products because 27 is odd. This last operation preserves $G=ZZ^T$. Since $Z^{-1}e=e/t$ at a nonzero determinant, the interval would force $3<t<5$ for the odd integer $t$, which is impossible.

This excludes circulant matrices and transitivity on rows up to simultaneous signed row and column permutations. For the latter, take $v$ to be the column-product vector. If $X_{\sigma(i),\tau(j)}=a_i b_j X_{ij}$ with signs $a_i,b_j$, then $v_{\tau(j)}=(\prod_i a_i)b_j v_j$ and $|(Xv)_{\sigma(i)}|=|(Xv)_i|$. For a sign cocycle satisfying $X_{i,j}X_{ij,k}=X_{j,k}X_{i,jk}$ on a group, take $v$ to be the row-product vector. Multiplication over $k$ gives $X_{i,j}v_{ij}=v_i v_j$ and again the absolute coordinates are constant. The determinant tables of [Brent and Yedidia](https://arxiv.org/abs/1801.00399) address the circulant subclass. We use no numerical results from their tables.

For normalized $X$ let $b_i$ be the determinant obtained by replacing its $i$th column by $e$. Cramer's rule and $q_{XX^T}(e)=\|X^{-1}e\|^2$ yield the necessary inequalities
$$
27(\det X)^2<25\sum_i b_i^2,\qquad \sum_i b_i^2<3(\det X)^2.
$$

## 2. Constant row sums and a triangle threshold

Suppose one Gram has a sign eigenvector. Transpose $X$ if needed and switch rows to turn this into $G e=t e$ for an integer $t$. Write $p_i$ for the row products of the switched $X$. From Hamming distances we have $G_{ij}\equiv-p_ip_j\bmod4$. Consequently $t\equiv-p_i\sum_jp_j\bmod4$ for every $i$. The sum is odd, so all $p_i$ coincide. As before, normalizing columns preserves $G$. We may now use $q_G(e)=27/t$, which gives $9<t<25$. Since $27t=\|X^Te\|^2$ is a sum of 27 odd squares, $t\equiv1\bmod8$, whence **$t=17$**.

Thus $Me=5e$ and $s=s_5=27/11$. Write $W=M-I$ for the symmetric weighted adjacency matrix. Every vertex has weighted degree 4. Off-diagonal weights are zero or one, except for at most one edge of weight $-1$ or 2. Write $T$ for the sum of the products of weights over unordered triangles. The trace identities below use
$$
D_2=\operatorname{tr}M^2,\quad C=\operatorname{tr}M^3,\quad
K=M^2-5M,\quad L=5D_2-C.
$$
With no exceptional edge, $D_2=135$ and $L=324-6T$. With one exceptional edge, $D_2=139$ and $L=332-6T$. These follow from $C=27+3\operatorname{tr}W^2+6T$.

### Integral and integrality losses

The matrix $K$ has zero row sums, and $\sum_{ij}M_{ij}K_{ij}=-L$. Write $\|K\|_F^2=\sum_{ij}K_{ij}^2$. With ordinary edges only, the entries of $K$ on the positions $M_{ij}=1$ sum to $-L$, and those on the positions $M_{ij}=0$ sum to $L$. Integrality gives
$$
\|K\|_F^2\ge\sum_{ij}|K_{ij}|\ge2L.
$$

For the exceptional pair $u,v$ of weight $a$, put $w=K_{uv}$. The value is the number of common ordinary neighbors of $u,v$ minus $3a$. Thus $w\ge3$ for $a=-1$, while $w\le-4$ for $a=2$ because each endpoint has only two ordinary neighbors in this case. The entries with $M_{ij}=1$ and those with $M_{ij}=0$ now sum to $-L-2aw$ and $L+2(a-1)w$, respectively. The diagonal entries $K_{uu}=K_{vv}=2$ contribute a further 4 to the sum of squares above the absolute-value estimate. Including the two exceptional positions separately yields
$$
\|K\|_F^2\ge 2L+4+2w(w+2a-1)\ge2L+4 .
$$

The eigenvalues $\lambda$ of $M$ are bounded above by the maximum absolute row sum, at most $h=5$ in the ordinary case or $h=7$ in the exceptional case. The scalar identity
$$
\frac1{1+x\lambda}
=z_5+x(5-\lambda)z_5^2+\frac{x^2(5-\lambda)^2 z_5^2}{1+x\lambda}
$$
gives the exact trace comparison
$$
27z_5-\frac{d}{dx}\log\det H(x)
=(D_2-135)xz_5+Lx^2z_5^2+x^3z_5^2\operatorname{tr}(K^2H(x)^{-1}).
$$
The last trace is at least $z_h\|K\|_F^2$, by simultaneous diagonalization.

Since $s=s_5$, integrating the left side gives $\log(B_5R^2/D(G))\le\log B_5$. Comparing fifth powers gives $1<B_5<133/125$. For $b=133/125$ we have $\log b\le (b-1/b)/2<621/10000$. But either of the following two assumptions forces the integrated right side to exceed $621/10000$.

- With only ordinary edges, $T\le39$ implies $L\ge90$. The lower bound is $90\int(x^2z_5^2+2x^3z_5^3)$.
- With one exceptional edge, $T\le49$ implies $L\ge38$. The lower bound is $\int(4xz_5+38x^2z_5^2+80x^3z_5^2z_7)$.

For exact rational verification of both inequalities, divide $[0,1/6]$ into eight equal subintervals. On each subinterval apply Jensen's inequality to the product of reciprocal affine factors, using the density $x^p$ for the displayed power $p$. The barycenter is $\int x^{p+1}/\int x^p$ with both integrals taken over that subinterval. See the functions `integral` and `arithmetic` in the script.

Consequently, we need **$T\ge40$ in the ordinary case and $T\ge50$ in the exceptional case**.

## 3. Removing an exceptional edge

Let $F$ be the simple graph consisting of the weight-one edges. An exceptional edge is removed, and we mark its endpoints. They have degrees 5 if $a=-1$ and 2 if $a=2$. The other 25 vertices have degree 4. Writing $c$ for the number of common neighbors of the marked endpoints, we have $T=T(F)+ac$, where $T(F)$ is the usual number of triangles.

Write $k$ for the number of subgraphs $K_5$ of $F$. They are disjoint. A degree-4 vertex in a $K_5$ determines the clique by its closed neighborhood. A marked vertex cannot belong to two cliques with otherwise disjoint vertex sets since that requires eight neighbors. The two marked vertices are nonadjacent. A clique containing a marked vertex occurs only for $a=-1$. Call that vertex pinned. It has exactly one edge leaving the clique. The other four vertices are saturated, in the sense that all their incident edges are accounted for. A clique without a marked vertex is an isolated component.

We have $k\le4$. Otherwise there are just two vertices outside the five cliques. A remaining degree-4 vertex could have at most one neighbor there and at most two contacts with pinned vertices. If the remaining vertices are both marked they have no possible neighbors.

For a vertex $i$ define its deficiency $\delta_i=\binom{\deg i}{2}-t_i$, where $t_i$ is the number of triangles through it. Each degree-4 vertex outside the cliques has $\delta_i\ge1$. If it has deficiency 1 and only degree-4 neighbors, its closed neighborhood forms a $K_5$ missing one edge. The three vertices of degree 4 inside this subgraph are saturated and have deficiency 1. The two peripheral vertices have deficiency 3. Each has a single external neighbor and that neighbor cannot meet any saturated vertex in the subgraph. Such groups of five are disjoint. Sharing a saturated vertex forces the same closed neighborhood, and a peripheral vertex cannot be joined to two disjoint triples of saturated vertices. Each group costs 9 in total deficiency.


When $a=2$, a vertex of degree 2 cannot be in a $K_5$ missing one edge, whose minimum degree is 3. So every degree-4 vertex outside those five-vertex groups and the cliques has deficiency at least 2. The $25-5k$ degree-4 vertices outside the cliques therefore cost at least $9(5-k)$. Since $c\le2$,
$$
150\le 3T=152-\sum_i\delta_i+6c\le152-9(5-k)+12 .
$$
This forces $k\ge3$.

When $a=-1$ the wedge total is 170. The triangle threshold gives
$$
\sum_i\delta_i+3c\le20.
$$
Each marked vertex has five ordinary neighbors, and their induced graph has maximum degree 3. Thus $t_i\le7$ at a marked vertex, and a pinned vertex has exactly six triangles. With $l$ pinned vertices, the two marks cost at least $6+l$. The number of degree-4 vertices outside the cliques is $u=25-5k+l$. At most $N=10-4l$ of them are adjacent to a mark. Take all disjoint groups just described that arise at a deficiency-1 center having no marked neighbor. If there are $b$ such groups, the remaining vertices cost at least 1 each, and at least 2 each if not adjacent to a mark. We obtain
$$
\sum_i\delta_i\ge
6+l+\min_{0\le5b\le u}
\left[9b+u-5b+\max(0,u-5b-N)\right].
$$
For $k=0,1,2$ and $0\le l\le k$ this bound exceeds 20. Again $k\ge3$.

### The residual graph with marks

There are $n=27-5k\in\{7,12\}$ vertices left after removing the cliques. The remaining $2-l$ marked vertices still have degree 5 or 2. Each pinned vertex had a single external edge. Its old neighbor is a remaining ordinary vertex because the other mark is nonadjacent and all ordinary clique vertices were saturated. Each such attachment leaves a vertex of degree 3, or a single vertex of degree 2 if both attachments coincide. All other vertices have degree 4. The remaining graph has no $K_5$. The marks and attachment vertices are recognizable by degrees in each case.

The removed cliques contribute $10k$ triangles and no triangle crosses from a clique to the remaining simple graph. To recover $c$ with both marks remaining, count common neighbors. With one remaining, check if it meets the one attachment vertex. With neither remaining, $c=1$ exactly when the attachment vertices coincide. The function `exceptional` enumerates these degree sequences and rejects adjacent marks. It starts with the weaker weighted threshold 48, allowing an upward correction of at most 4 from the exceptional edge for $a=2$. Of 15 terminal simple graphs, five have $T=48$, all with $D(G)<R^2$. None reaches $T=50$.

## 4. The ordinary graph

We now have a 4-regular simple graph on 27 vertices. Remove its $k$ isolated $K_5$ components. Separate the following further blocks.

- $b$ copies of $K_5$ minus one edge. Each has two free ends, at its nonadjacent peripheral vertices.
- $a$ copies of $K_4$ outside those blocks. Each has four free ends.
- $o$ isolated octahedral components, each a $K_6$ minus a perfect matching.
- A residual graph on $r$ vertices, now denoted by $P$.

The near-complete five-vertex blocks are disjoint by the deficiency argument. Any $K_4$ meeting one of these blocks lies within it, since a saturated core vertex has no outside neighbor and each peripheral vertex has just one. Two other copies of $K_4$ meeting in one or two vertices violate the degree bound, while an intersection of size three gives a $K_5$ or a $K_5$ minus one edge. Thus all the indicated blocks are disjoint and $P$ has no $K_4$ or octahedral component.

For $x\in P$ put $q_x=4-\deg_P x$, and let $n_j$ count vertices with $q_x=j$. The number $\sum j n_j$ is even and at most $2b+4a$. When $a+b=1$ all the free ends must go into $P$. When $a=b=1$ at most two edges can join the two blocks, so $\sum j n_j\ge2$. A vertex of $P$ cannot be adjacent to three vertices of any $K_4$ block, since that would exhibit a $K_5$ minus one edge or a $K_5$.

Triangles crossing between blocks must consist of two vertices of one $K_4$ and one vertex of $P$. Indeed every block vertex has at most one external edge and the two free ends in a five-vertex block are nonadjacent. Write $p$ for the number of pairs consisting of a four-vertex block and a residual vertex to which that block sends two edges. We have
$$
\begin{aligned}
27&=5k+5b+4a+6o+r,\\
T&=10k+7b+4a+8o+p+T(P),\\
p&\le\min(2a,n_2+n_3+\min(a,2)n_4).
\end{aligned}
$$

### A bound on triangles in the residual graph

We use the inequality
$$
5\bigl(4r-3T(P)\bigr)\ \ge\
4r+3n_1+11n_2+16n_3+16n_4 .
$$
For the proof let $t_x$ count triangles through $x$ in $P$ and call $4-t_x$ its cost. Each neighborhood is triangle-free and has at most four vertices. Thus $t_x\le4$, with equality exactly when the neighborhood is a four-cycle. Call those vertices centers.

Suppose two adjacent centers are $v,a'$. Write the neighbors of $v$ in cyclic order as $(a',b',c',d')$. The fourth neighbor $y$ of $a'$ must meet $b'$ and $d'$ as the neighborhood of $a'$ is a four-cycle. The four vertices $v,a',b',d'$ are now saturated. The edge $c'y$ cannot occur, for it would complete an octahedral component. Therefore $b',d'$ have cost 1 and $c',y$ have cost 2. A possible extra neighbor at either of the latter vertices cannot meet a saturated neighbor. In this group of six, the total cost is 6, with only $c',y$ possibly having $q_x=1$ and all other $q_x=0$.

To justify grouping, a noncenter adjacent to a center sees it with degree 2 inside its neighborhood. This neighborhood is triangle-free with at most four vertices and at most three edges. At most two of its vertices have degree 2, and two such vertices must be adjacent. It follows that groups for adjacent centers and closed neighborhoods of isolated centers are pairwise disjoint. For a center with no neighboring center, all four neighbors have $q_x\le1$ and cost at least 1. Each neighbor with $q_x=1$ has cost at least 2, so the group of five costs at least 4 plus its number of vertices with $q_x=1$. Both kinds of groups satisfy the displayed inequality after summing within the group. The remaining noncenters have respective minimum costs $1,2,3,4,4$ for $q_x=0,1,2,3,4$, which also suffice. Summing proves the bound.


## 5. Checking the finite graphs

The code uses the following covering procedure. Repetitions are allowed, so none of the terminal counts claims to be a count of isomorphism classes.

1. For fixed $k$, `configurations` iterates over $b,a,o$ and $n_0,\ldots,n_4$. It applies the preceding order, free-end, and triangle inequalities to test whether $T\ge40$ is possible. For $k=0,1,2,3,4$ it leaves respectively $0,1,28,19,1$ choices.
2. For each prescribed residual degree sequence in nonincreasing order, `graphs` covers the simple graphs up to degree-preserving relabeling. To see why its two ordering tests are safe, take a representative with lexicographically largest strict upper triangle in row order. Within any group of future vertices having equal degrees and equal sets of earlier neighbors, the new neighbors must come first. Otherwise swapping a missed earlier vertex and a selected later vertex improves the string. Also, two consecutive vertices of equal degree must have neighbor rows in nonincreasing order after omitting the columns of the pair. A swap compares first at any earlier differing neighbor and then at any later differing neighbor. The entry of the pair is unchanged. Both tests are necessary for the chosen representative.
3. The search enforces remaining degree capacities. When the edge $ij$ with $i<j$ is added, the common neighbors earlier than $i$ complete precisely the triangles whose largest two labels are $i,j$. A forbidden clique is detected at its largest two labels in the same way by testing for a smaller clique in the earlier common neighborhood. After processing a row, as-yet uncounted triangles either have three future vertices or exactly two. An upper bound for the former is the sum of remaining wedge counts at future vertices divided by three. A bound for the latter is the sum over processed vertices of the number of pairs of their future neighbors. This justifies the triangle cutoff.
4. For the ordinary graph, `pairings` joins the free ends between distinct blocks or from blocks to residual vertices, iterating over all multiplicities consistent with the degrees. The exchangeable ends in each block may be assigned in any fixed order. For a $K_5$ minus one edge the two peripheral vertices are interchangeable. For a $K_4$ all four vertices are interchangeable. Requiring all attachments to the same residual vertex from the same block to have multiplicity at most two is justified above. The function `build` restores a full adjacency matrix apart from isolated $K_5$ components.

As a check on the pruning implementation, the function `miniature` separately visits all 32,768 labeled simple graphs on six vertices. It constructs the 156 orbits by closure under adjacent swaps, then compares the graphs returned by `graphs` in 793 queries on the degree sequence, forbidden clique size and triangle threshold. This regression test uses no ordering criterion in the reference calculation. It does not replace the preceding covering argument.

Let $m$ be the number of isolated $K_5$ components suppressed in the determinant calculation. In the ordinary case $m=k$ and in the marked case $m=k-l$, always positive for the graphs checked. Let $B$ be the remaining principal submatrix of $A=7I+W$. Each suppressed component contributes $11\cdot6^4$ to $\det A$. As $4-s=17/11$,
$$
D(G)=17\cdot11^{m-1}6^{4m}\det B .
$$
The determinant is evaluated by fraction-free elimination, with positive pivots and zero remainders checked. Strict diagonal dominance with positive diagonal holds for $B$, including at the two possible marked vertices.

For $k=1,2,3,4$ the ordinary search reaches $1,89,330,3$ terminal matrices, respectively. Only 19 for $k=3$ and three for $k=4$ reach $D(G)\ge R^2$. Their distinct residual determinants are as follows.

| $k$ | Values of $\det B$ |
|---:|---|
| 3 | 8765150625, 8774583125, 8787127536, 8793130500, 8797288500, 8814826944, 8897205625 |
| 4 | 620928, 628331 |

A second pass `direct` bypasses the block and triangle-deficiency pruning for $k=3,4$. It covers all 4-regular residual graphs on 12 or 7 vertices with no $K_5$ at the required triangle threshold, and returns the same nine values. For each value, the script explicitly checks that $D(G)$ lies strictly between consecutive squares. One can also see the obstruction directly. In eight rows of the nine-value list $17\nmid\det B$, so the exponent of 17 in $D(G)$ is one. The remaining value is
$$
8814826944=2^6\,3^5\,7\,11\,17\,433 .
$$
Here the exponent of 3 in $D(G)$ is $5+4\cdot3=17$, again odd.

Since every sign matrix has determinant divisible by $2^{26}$ by row subtraction, $D(XX^T)$ would have to be a square. This finishes the proof of claim 3 subject to the finite check.

## Reproduction and next steps

Run `python -B research/Order27/regular_check.py` from the repository root, with assertions enabled and Python 3.10 or later. No archive or package download is involved. The rational checks cover the numerical inequalities, and the graph code covers the finite cases after the mathematical reductions. For the separate inverse-sum diagnostic on the archived matrices run `python -B research/Order27/verify.py --histogram`. Its recorded range is $55/49$ to $19/7$. Neither endpoint is assumed to be extremal outside the archive.

For formalization, the inverse-sum argument and the residual graph checks separate naturally. One can first prove the two tangent comparisons on the positive definite segment, which would already give the restriction on constant absolute images. The resolvent estimate and finite graph certificates are needed for the sign-eigenvector condition. The proof uses exact rational inequalities but still requires real calculus or an equivalent comparison for the determinant. No claim of historical priority is made.

