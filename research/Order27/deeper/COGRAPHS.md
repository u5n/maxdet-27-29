# An induced path required by hypothetical improvements at order 27

This is a separate mathematical argument with a finite, exact Python calculation. It uses the matrix estimates and concrete archive exclusions described below. **The cotree enumeration is outside Lean.** Neither this result nor the deeper deletion scans enter the compiled proof of the bound in [Residual.lean](../Residual.lean).

## Statement

Let $X$ be a normalized $27\times27$ sign matrix. Normalization requires every row and column product to be $+1$. Put $R=198087192576$ and suppose that $|\det X|\ge 2^{26}R$. For a Gram matrix $G$ let $\Gamma(G)$ have the 27 indices as vertices and a simple edge $ij$ precisely when $i\ne j$ and $G_{ij}=3$. In particular a pair with entry $-5$ or 7 is a nonedge.

**If either $\Gamma(XX^T)$ or $\Gamma(X^TX)$ has no induced four-vertex path $P_4$, then $|\det X|=2^{26}R$ and both Grams are simultaneous permutations of the standard $6+7+7+7$ block model.** Conversely both standard graphs are disjoint unions of cliques, so both are $P_4$-free. In particular any strict improvement must contain an induced $P_4$ on each side. After normalization, this is a four-index witness that must be present in every remaining counterexample. It does not force the absence of a marked nonedge among those four indices.

This restriction is independent of the method that cuts off the deletion search at distance six. The calculation here covers all $P_4$-free graphs, even those very far from a union of cliques.

## Graphs and matrices

A *cograph* is built from singletons by disjoint unions and complete joins. A complete join adds every edge between its children. Exactly the graphs without an induced $P_4$ arise. Indeed $P_4$ and its complement are connected, so these two operations preserve absence of induced $P_4$. Conversely a connected $P_4$-free graph on at least two vertices has disconnected complement. For the induction step with at least three vertices, choose a vertex $v$ whose deletion preserves connectedness, for example a leaf of a spanning tree. The complement after deletion has components $V_1,\ldots,V_t$ with $t\ge 2$ by induction. If the whole complement were connected, $v$ would have a nonneighbor in each $V_i$ in the original graph. It also has a neighbor in some $V_i$. Within that $V_i$, use complement connectedness to take a neighbor $y$ and nonneighbor $z$ of $v$ with $yz$ absent. Choose a nonneighbor $x$ of $v$ in another component. Then $v,y,x,z$ induce the forbidden path. The two-vertex case is immediate.

This proof gives a unique reduced tree up to ordering the children. At each node use the connected components if disconnected, otherwise the components of the complement. Equal successive operations are flattened. The `node` function in [cographs.py](cographs.py) sorts the children as tuples after flattening, so equality of trees is ordinary tuple equality.

First consider an **ordinary** relaxation with off-diagonal entries $-1,3$. Then

$$
G=4A-J,\qquad A=7I+\operatorname{Adj}(\Gamma(G)).
$$

At each subtree, write $D=\det A$ and $S=e^T\operatorname{adj}(A)e$ for the corresponding principal block, with $e$ the all-ones vector. Thus $D$ in this note is the determinant of $A$, and the normalized determinant of the order-27 Gram is **$4D-S$**. For $A$ positive definite, $A-\theta J$ is positive definite if and only if $D-\theta S>0$ for $\theta\ge0$. This follows by taking a rank-one Schur complement.

The singleton data are $(7,1)$. If the two children have pairs $(D,S),(d,s)$, their combination is

$$
\begin{array}{c|cc}
 & D_{\rm new} & S_{\rm new}\\ \hline
\text{union} & Dd & Ds+Sd\\
\text{join} & Dd-Ss & Ds+Sd-2Ss .
\end{array}
$$

The union formula is block diagonal. For the join the off-diagonal blocks of $A$ are $ee^T$. Eliminating the second child leaves the first block minus $(s/d)J$, so positive definiteness is equivalent to $Dd>Ss$. For either operation the formula for $S_{\rm new}$ follows by taking the coefficient of $-\theta$ in $\det(A_{\rm new}-\theta J)$. These formulas involve only integer additions and multiplications.

## Upper envelopes in both directions

The search distinguishes two uses of a subtree. It may be chosen to **maximize** the final determinant, or it may be a **specified** subtree that one wants to keep. The two directions of the dynamic program perform different tasks.

### Optimizing a subtree

For each size $n$, let $P_n$ contain pairs sufficient to maximize $D-\theta S$ whenever that maximum is positive and $\theta\ge 1/4$. Only positive definite $A$ are considered. Take the singleton as above. Combine pairs from smaller lists in all possible splits and both operations. Discard nonpositive joins and any output with $4D-S\le0$. Keep only lines $D-\theta S$ that are maximal somewhere on the interval $[1/4,D/S]$. The line test intersects the pairwise linear inequalities with this interval using integer cross products. Every tie at a positive maximum is allowed.

To justify maximizing separately in each child, fix a feasible parent and keep the second child $(d,s)$ fixed. For either operation, the parent's objective is

$$
(d-\theta s)(D-\theta' S),\qquad
\theta'=\theta+\frac{(\epsilon-\theta)^2s}{d-\theta s},
$$

where $\epsilon$ is 0 for a union or 1 for a join. The coefficient $d-\theta s$ is positive by principal restriction, and $\theta'\ge\theta$. A maximizing replacement for the first child at $\theta'$ preserves positive definiteness by the Schur complement. It cannot decrease the objective. Repeating with the second child proves the induction for $P_n$. This argument applies as well with fixed families of allowed connected components, as used for suffix bounds below.

### Bounding the possible surroundings of a specified subtree

A surrounding tree of unions and joins acts on the specified pair by a linear form $aD-bS$. At the full root take $(a,b)=(4,1)$. Passing through a sibling with pair $(d,s)$ gives the following two coefficient pairs.

$$
\begin{aligned}
U((a,b),(d,s))&=(ad-bs,\ bd),\\
J((a,b),(d,s))&=(ad-bs,\ bd+(a-2b)s).
\end{aligned}
$$

When the objective on the parent is positive and its shifted matrix is positive definite, $ad-bs>0$ by principal restriction. The transformed ratio of second to first coefficient is $\theta'\ge\theta=b/a$ as above.

Define $Q_n$ from larger sizes, starting at $Q_{27}=\{(4,1)\}$. For every sibling size $i>0$ with $n+i\le27$, combine $Q_{n+i}$ and $P_i$ by both transformations, retaining positive first coefficient. Then take the upper envelope of $a-bu$ on $0\le u\le4$. This domain contains $u=S/D$ for every principal block of a positive definite full $G$.

Define $Z_n$ the same way subject to the extra condition that there must be at least one complete join on the path **above** the specified subtree. Put $Z_{27}=\varnothing$. For the first join above a specified subtree use $J(Q_{n+i},P_i)$. An immediate union uses $U(Z_{n+i},P_i)$, because some later step still has to be a join.

For clarity, the induction is an upper-bound argument. For any feasible completion with a specified subtree, first keep its parent fixed. The parent has a bounding form in the larger-size list giving at least the completed value. It is positive at that parent, whose $A$ is positive definite, so the shifted matrix for this form is also positive definite. Now hold the specified subtree fixed and improve the sibling for this particular form, using $P_i$ by the preceding argument. This gives a child form among the computed candidates with value at least the original one. The envelope step preserves the maximum at the specified $u$. For $Z$ the chosen immediate operation and any required join higher up are handled by the two cases in the recurrence. No converse about arbitrary coefficient pairs being attainable is needed.

### Generating actual connected components

Build actual reduced cotrees by size. Both children of a node with another join above them belong to the list retained under the $Z$ bound. Keep a constructed tree as a possible interior subtree if some $(a,b)\in Z_n$ satisfies $aD-bS\ge R^2$. A nontrivial connected component has a join at its root, so **both its children** likewise come from the interior lists. Keep the connected result when $Q_n$ permits $aD-bS\ge R^2$. Include singletons. One can use binary bracketings throughout and flatten afterward. Every strict descendant of a connected component has a join above it, including a partial group of children obtained by bracketing that component's root join. This proves coverage.

The interior lists are already empty at size 12 and larger. The largest retained connected component has size 12. These cutoffs are computed consequences of the two envelopes. For comparison, the separate test on six vertices examines all 32,768 labeled graphs and checks that the 66 reduced cotrees obtained by rejecting induced $P_4$ agree with the interior lists at that size. It checks both stored integers for each of those labeled cographs by determinant elimination.

Finally enumerate partitions into sizes of retained components. Order the sizes nonincreasingly and the trees of equal size by a fixed tuple order. For any remaining size list $L$, `suffix` computes supporting pairs for disjoint unions of components of those sizes, using the same maximizing argument as for $P_n$. It is safe to ignore the index order restriction for this upper bound. A prefix of pair $(D,S)$ can be dropped whenever all remaining pairs $(d,s)$ satisfy $(4D-S)d-Ds<R^2$. If a high completion existed, the remaining graph would have a positive objective at $\theta=D/(4D-S)\ge1/4$ and the list would preserve its maximum. The empty suffix has pair $(1,0)$.

## A possible exceptional pair

By [High.entries](../Correction.lean) and [High.at_most_one](../OneException.lean), a relaxation above the cutoff may have a single pair with entry $-5$ or 7. Replacing this entry and its symmetric copy by $-1$ increases the determinant **and preserves the 3-graph**.

Here are details of that step. Delete the two endpoints and write the remaining principal block as $C$ and the two joining columns as $x,y$. Put $u=x^TC^{-1}x$, $v=y^TC^{-1}y$, $b=x^TC^{-1}y$. At entry $t$ the residual determinant factor is

$$
(27-u)(27-v)-(t-b)^2.
$$

By the [25-vertex maximum](../Extremum.lean), $U=1036520917757853696000$ bounds $\det C/4^{24}$. Hence $(27-u)(27-v)\ge16R^2/U>24^2$, with both factors positive. The arithmetic-geometric mean inequality implies $u+v<6$. Cauchy–Schwarz gives $|b|\le\sqrt{uv}<3$. For $t=-5$ or $7$ this yields $|-1-b|<|t-b|$. The residual two-by-two matrix stays positive definite since the diagonals are unchanged and its determinant increases. This also justifies applying the ordinary enumeration to the unmarked graph of an exceptional candidate.

The pair lies either inside one connected component or between two components. Consider exactly the one or two components involved. Their ordinary union must be able to extend to a high full graph by a disjoint union of the remaining size. Check this using $P_{27-n}$ for a union of size $n$, taking $P_0=\{(1,0)\}$. The test also applies to each component individually. For every surviving choice, try every relevant unordered nonedge with both marks. The other components remain unrestricted among the possible ordinary components enumerated above.

For the rank-two calculation, take $B=\operatorname{adj}(A)$ on the component or component pair in question. Put $a=B_{ii}$, $b=B_{jj}$, $c=B_{ij}$, $u=(Be)_i$, $v=(Be)_j$. The code computes each component's adjugate by integer elimination and checks the identity $AB=DI$, as well as the sum of all its entries. On a disjoint pair, multiply each adjugate by the other component's determinant. To change a zero of the adjacency matrix to $t=-1$ or $t=2$ in both symmetric positions, use

$$
\begin{aligned}
D'&=\frac{(D+tc)^2-t^2ab}{D},\\
S'&=\frac{D'SD-2t(D+tc)uv+t^2(av^2+bu^2)}{D^2}.
\end{aligned}
$$

The first identity is the determinant lemma for the two-coordinate update. For the second, evaluate $D'e^T(A+t(e_ie_j^T+e_je_i^T))^{-1}e$ by the two-coordinate inverse formula. Only positive $D'$ matter. Both divisions are checked for zero remainder. Test $4D'>S'$ and the extension bound with $P_{27-n}$ before enumerating all ordinary suffixes as above. There are 1,701,852 tested placements after the preliminary filters. The suffix search starts from 17,854 marked pieces for $-5$ and 181 for $7$.

## Terminal check and classification

The order-27 record cutoff is $4D-S\ge R^2$. The actual ordinary count is by reduced cotrees, one per isomorphism class. The exceptional count includes marked placements and does not quotient by every automorphism of the underlying cograph.

| Case | High presentations | Squares | Odd-prime obstruction | Excluded archive match | Standard model |
|---|---:|---:|---:|---:|---:|
| Ordinary | 1,682,319 | 329 | 277 | 51 | 1 |
| Exceptional, either kind | 995,512 | 235 | 194 | 41 | 0 |

Among the exceptional squares 233 have an entry $-5$ and two have an entry 7. For all 564 squares the program constructs the full matrix and checks its determinant and positive leading minors. The [stored witnesses](cograph-squares.tsv) use either the [odd-prime diagonal obstruction](README.md) or a concrete entrywise permutation to [Archive27.classify_permuted](../../Archive27/Main.lean). The non-excluded entry is precisely the archive winner 2761, with deletion distance zero. It is a union of cliques. Therefore [Four.deletion_iff](../Deletion.lean) forces both Grams to be the standard model and the absolute determinant to equal $2^{26}R$. The transpose gives the same implication from the opposite side. No coverage property of the archive is assumed.

For ordinary cographs the deletion size is especially easy to track. Record the two numbers $w$ and $c$ of vertices in a largest clique and a largest induced disjoint union of cliques. On a disjoint union take the maximum $w$ and sum the $c$ values. On a join sum the $w$ values and take the larger of this sum and the largest child $c$. Indeed if vertices are chosen from two or more children of a join, the induced graph is connected, so to be clustered it must be a clique. The required distance is $27-c$.

The following table is restricted to **ordinary cographs** at the high cutoff. A row for distance $d$ counts exact distance $d$. For all eleven distances the maximizer is unique up to permutation. The maximum at a given distance also bounds the higher distances within this subclass, since these eleven values strictly decrease. No general relaxation bound at distances 7 or higher is inferred from this restricted search.

| $d$ | Ordinary classes | Maximum normalized Gram determinant |
|---:|---:|---:|
| 0 | 1,292 | 41939062234274385100800 |
| 1 | 17,296 | 41723763250933876654080 |
| 2 | 95,031 | 41498502183737125502976 |
| 3 | 277,042 | 41263084233164281872384 |
| 4 | 464,919 | 41008724608407416340480 |
| 5 | 459,578 | 40745658448315621785600 |
| 6 | 269,647 | 40473741836494213632000 |
| 7 | 85,566 | 40181383940917000320000 |
| 8 | 11,511 | 39882273507101215008000 |
| 9 | 433 | 39576325002895835784000 |
| 10 | 4 | 39256600278625399530000 |

One can recognize every maximizer from [the full representatives](cograph-maxima.tsv). Start from three four-vertex cliques and three five-vertex cliques. Delete one internal edge at a time, using disjoint edges in each component. Use the three four-vertex cliques once each, then once each again. Next use the three five-vertex cliques once each, then one of them a second time. This also gives an independent determinant calculation. For component sizes $l_i$ and internal matching sizes $m_i$, put $q=\sum m_i$ and $r_i=(5l_i+2m_i)/120$. Then

$$
\det G=24^{27-2q}(24^2-16)^q
\prod_i(1+4r_i)\left(1-\sum_i\frac{r_i}{1+4r_i}\right).
$$

Indeed begin with $24I-4A_M$ for the adjacency matrix $A_M$ of the omitted matching. Its inverse has quadratic value $r_i$ on the indicator of component $i$. Add $4J_{l_i}$ in each component and subtract $J$ globally. The determinant formula follows by successive rank-one updates.

## Reproduction

Run the following from the repository root using Python 3.10 or later. Only standard-library modules and scripts in this directory are used.

```sh
python3 -B research/Order27/deeper/cographs.py
python3 -B research/Order27/deeper/review.py
```

The [complete run](cograph-check.log) records envelope sizes, surviving connected trees, partition and terminal counts, and table hashes. The first command verifies both tables byte for byte. The optional `--emit DIR` writes regenerated tables in a new directory. Each triangle lists the strict lower triangle in row order. The characters `x`, `0`, `1` and `2` mean $-5,-1,3,7$ respectively. The column `kind` records zero for the ordinary case and the exceptional entry otherwise. Witness conventions are those of [the deletion scans](README.md).

The second command performs an [independent check](review.log) of the supplied matrices and obstructions. It reverses the order of elimination and uses rational arithmetic, recovers the graph decomposition from the matrix and verifies the stated distance. It does not rerun the tree search. Both commands are external checks. The proof of exhaustive cotree coverage, the exceptional update and the enumeration would need to be formalized to include the induced-path conclusion in the Lean statement.

