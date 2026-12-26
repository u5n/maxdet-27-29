# Order 29 above the integer cutoff

The theorem in [Result.lean](Result.lean) applies to all square matrices
of order 29 with entries ±1. It proves
$|\det X|\le 2^{28}(7^{15}-1)$. Writing $|\det X|=2^{28}k$, a strict
improvement on the Solomon value must satisfy
$320\cdot7^{12}<k<343\cdot7^{12}$. There is no assertion that $k$
is always a multiple of $7^{12}$.

## Why the certificate proves coverage at this threshold

1. Normalize row and column products and choose the side with the
   smaller maximum equal-column class of the shifted Gram. The other
   side may have the same maximum. See `Upper29.closed` in
   [Route.lean](Route.lean).
2. Given a hypothetical large determinant, `Exact.path` supplies a
   chain of greedy one-point extensions. `Completes` records the
   inequalities for every remaining step. When the old prefix has
   order $r$, determinant $D$, the extension has determinant $D'$,
   and $T$ is the square of the target absolute determinant, the
   inequality is $T D^{28-r} < (D')^{29-r}$.
3. Keep an injective placement of each stored prefix in the actual
   Gram. A swap of equal shifted columns, together with the matching
   swap of rows, preserves the prefix. Minimize a weighted sum over
   placements to make consecutive equal classes admit ordered
   extension entries. [Sorted.lean](Sorted.lean) justifies this step.
   No assumption about a canonical labeling program is needed.
4. At a stored prefix $A$ with extension row $x$, the page certifies
   an integral lower triangular elimination and positive scale $W$.
   The Schur multiplier $D'/D$ becomes $E/W$ with
   $E=29W-\sum_i c_i(L_i x)^2$. The supplied floor $F$ is checked
   by $D F^{29-r}\le T W^{29-r}$. Every genuine extension has
   $E>F$. Even a conservative floor would therefore be safe. See
   [Border.lean](Border.lean) and [Algebra.lean](Algebra.lean).
5. Write each entry as $1+4t$ with $-7\le t\le6$. The two monotone
   searches start at $t=0$ and $t=-1$. Only one signed contribution
   is subtracted at a time. `ray_safe` and `Valid.traverse` in
   [Traversal.lean](Traversal.lean) prove that each admissible row
   reaches the end of its branch.
6. Each surviving row must either violate a proved maximal-deletion
   probe, lie strictly between consecutive squares at the last
   step, or match an explicitly checked edge. A proposed integer
   square root need not be exact for the open-gap test to be safe.
   [Pass.lean](Pass.lean), [Place.lean](Place.lean) and `next_step`
   verify these implications and each reindexing.
7. The 125 files under [Steps](Steps) supply the Boolean page proofs.
   [Leaves.lean](Leaves.lean), the four tail files and [Stem.lean](Stem.lean)
   propagate the terminal exclusions in reverse. The final rule
   reaches the unique single-entry start. There are 696 stored
   order-28 nodes and 37 terminals. See the
   [terminal rules](Terminal/README.md) for the split into 21 and 16.

The Python emitter is included in [generators/upper](../generators/upper).
`python3 -B research/regenerate.py --upper` checks the generated sources
byte for byte. The independent [pilot](../pilot/README.md) explains why
the original C++ code retains a different number of terminal rows at the
same threshold. All 37 were handled directly in this proof.
