# Upper29 terminal certificates

The 37 named statements in [Terminal.lean](../Terminal.lean) refer directly to
`Upper29.g29_0` through `Upper29.g29_36`. Each excludes an order-29 row Gram
on the smaller side when the absolute determinant exceeds
`2^28 * (7^15 - 1)`. The smaller side is defined by the size of a largest
equal-column class of the Gram matrix minus 28 times the identity.

[Rules.lean.in](Rules.lean.in) gives two generic implications.

* In 21 leaves every nonzero deviation of `D` from the zero matrix touches
  a designated pair of indices, where `G = 28 I + J + 4 D`. Removing that
  pair leaves a 27-row panel, so `Exact.DoublePanel.bound` applies.
* In the other 16 leaves the first 18 columns of `D` vanish. One row or
  the sum of two rows of `D` modulo 2 has support exactly a specified pair.
  This links the two coordinates on the small integer kernel. Their Gram
  inner product has absolute value at most five. On the opposite side a
  shifted-column class has at least 18 members, so
  `Exact.Fibre.Class.thin` yields the impossible inequality
  `2 * 18 ≤ 29 + 5`. This second test needs no determinant threshold.

The Python generator proposes only two or four indices per leaf. Each
result is rechecked directly in Lean using `decide +kernel`. Neither the
Python search nor a numerical determinant label occurs as a premise of
these theorems. Coverage of the leaves from the initial one-point node
belongs to the rest of the Upper29 development.

From the research directory with `Upper29.Nodes`,
`Catalogue29.Smaller`, and `Order29.Panel.Bound` built on the pinned
Lean path, run `python3 -B Upper29/Terminal/check.py` to compare the
regenerated source, build the theorem file with warnings as errors and replay
it in a separate `leanchecker` invocation. The replay uses the same Lean
kernel. The run log [check.log](check.log) records source digests and
axiom reports. The rules template and small certificates are compiled into a single
module to avoid concurrent replay of prefix-matched modules.
