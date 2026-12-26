# Solomon Gram · 18 × 18 core

## 范围

本目录限定在 29 阶 Solomon Gram。设 $X$ 为符号矩阵，行 Gram 为
$28I+U C U^{\mathsf T}$，其中 $U$ 是五个行类的指示矩阵。
固定的 [Types29.Basic](../../Types29/Basic.lean) 给出
$s=(18,4,3,3,1)$ 与 $C=C_{320}$。下文按此顺序记五类为
$A,B,C,D,E$。字母 $C$ 按上下文区分类名和矩阵。

| 结论 | 核验范围 |
|---|---|
| 任意具有该行 Gram 的矩阵，经列变号后两侧属于同一模型，双方块和表固定 | Lean，见 [Solomon](../Solomon.lean) 的 `Types29.dual320` |
| 边界的负匹配、核心的七元行、标签边际、图相容条件 | Lean，见 [Mates](Mates.lean)、[Structure](Structure.lean) |
| 同时反射四行和四列保持该模型，且有实例改变 HT 类 | Lean，见 [Structure](Structure.lean) 中的 `reflect_frame` 与 `Example.pair` |
| 7,896 套标签、20 个标签轨道、31,930 个固定标签解、4,918 个 H 类与 2,627 个 HT 类 | **外部精确计算**。Python 与 C++20 分别从空表生成，逐字节对比原始解与代表 |
| 四行四列反射在 H 类上有 54 个不动点，与转置共同生成 1,385 个轨道 | **外部精确计算**。双实现逐一对比对合映射 |

在 336 个自对偶 H 类里，每个类都有对称代表。若只允许行与列作同一置换，
规范化的对称代表分为 408 类，迹取 1 的有 398 类，迹取 −7 的有 10 类。
其中 8 个 H 类同时容许两种迹。此处也是**外部精确计算**，复核见
[Packed](../Packed/README.md)。

这组数字仅针对固定 Gram，未覆盖其它 Gram 的等号型。Lean 没有证明
20 张图的完全枚举，也没有证明 4,918 个 H 类的数量。外部计算的
复核命令从仓库根目录执行，依赖 Python 3.11 以上、C++20 与常用 Unix 工具。

```sh
bash research/Archive29/Census/verify.sh
```

所有搜索只用整数。脚本不连接网络，不读取既有解作为搜索起点。
它在临时目录创建两份完整解表，要求两表字节一致，并核对下列压缩材料。

- [labels.txt](labels.txt) 每行依次为零基轨道号、18 位边词、稳定子阶数、图顶点数、18 团数、H 类数。
- [classes.txt](classes.txt) 每行依次为零基 H 类号、标签轨道号、自同构阶数、转置类号、18 个递增的正号掩码。每个掩码用低 18 位指示核心列，最低位是第 0 列。
- [reflection.txt](reflection.txt) 每行是零基 H 类号和四行四列反射后的 H 类号。

## Sources and scope of the comparison

Richard P. Brent's [order-29 catalogue](https://maths-people.anu.edu.au/~brent/maxdet/order29/)
credits Bruce Solomon with this Gram. It lists 4,918 known H-classes,
336 self-dual H-classes and 2,627 HT-classes, obtained by randomized
decomposition. Its description and these totals were checked online on
2026-12-25 UTC. We did not import its solution file or use its representatives
to construct the tables. Agreement concerns the reported counts and group
orders. No itemwise identification against that catalogue has been attempted.

Our simultaneous row and column reflection below differs from a switch
on one closed quadruple. See W. P. Orrick, [On the enumeration of some
D-optimal designs](https://arxiv.org/abs/math/0511141), for switching
terminology. The two-sided operation does not challenge reports on the
applicability of the usual single-side switch. No priority claim is made.

## Mathematical handoff

Let $P_i$ denote the set of positive entries of row $i$. After normalization
the weights are $(11,13,9,9,11)$, and the numbers of positives by block
in row and column orientation are

$$
\begin{pmatrix}
7&2&1&1&0\\
9&3&0&0&1\\
6&0&2&0&1\\
6&0&0&2&1\\
0&4&3&3&1
\end{pmatrix}.
$$

These numbers follow from the energy equation on the five class sums
and the prescribed column products. For distinct rows the intersection
size follows from
$4|P_i\cap P_j|=2|P_i|+2|P_j|-29+(XX^{\mathsf T})_{ij}$.

### Boundary and labels

For each of $B,C,D$, the diagonal square has one negative in every
row and column. Permute the columns within each square to put these
negatives on its diagonal. Crosses between different groups in
$B,C,D$ are negative. The singleton is positive throughout the boundary
and negative against $A$.

An ordinary column in $A$ is now labelled by a pair of points of $B$,
one point of $C$ and one of $D$. These are its positive entries among
the ten special rows. There are eighteen such columns. Each pair
of $B$ occurs three times. Each $B,C$ point pair and $B,D$ point
pair occurs three times. Each $C,D$ pair occurs twice. The same
requirements apply to row labels by transposition.

No complete label can occur twice. If two columns shared
$(\{a,b\},c,d)$, the six columns carrying $c$ would include at most
four carrying $a$ or $b$, since each of $a,b$ occurs three times there
and at least two columns contain both. At least two columns carrying
$c$ must therefore use the complementary $B$ pair. The same argument
applies to $d$. The two sets of complementary columns are disjoint,
since the only two columns carrying both $c$ and $d$ were already used.
This contradicts multiplicity three of the complementary pair.
Both programs also allow repetitions at the start and check their
absence at the end.

### From the boundary to a graph

Write $R_j$ for the label of column $j$. A core row is a seven-subset
$S$ of the ordinary columns, plus its own label $P$. For a point $b$
of $B$, the number of $j\in S$ with $b\in R_j$ is
$3+\mathbf{1}_{b\in P}$. For a point of $C$ or $D$ replace three by
two. This recovers $P$ uniquely when the row is possible. The identity
follows by subtracting the outside intersection from the required
pair intersection with the matched special row.

Two ordinary rows $(S,P)$ and $(T,Q)$ are compatible just when
$|S\cap T|+|P\cap Q|=4$. Distinct rows have distinct seven-subsets.
An 18-clique with all eleven outside scalar products checked for each
vertex gives exactly the prescribed Gram. Conversely every normalized
solution gives such a clique. The roles of rows and columns can be
interchanged.

### Quotient and two independent searches

H equivalence allows row and column permutations and sign changes.
For matrices with all row and column products one, each row multiplier
must equal the common product of column multipliers. Odd order then
forces all column multipliers to agree with that same sign. Their
net action on entries is trivial. An automorphism of the normalized
Gram preserves the classes given by equality of rows of $G-28I$.
The sizes distinguish $A,B,E$, leaving only a possible exchange of
$C,D$. After the negative matches are aligned, the permutations on
the two sides of $B,C,D$ must agree. In particular an exchange of
$C,D$ has to occur on both sides, since only the own square has
positives there. The resulting boundary group is
$S_4\times((S_3\times S_3)\rtimes S_2)$ of order 1,728.

Use one representative for the column label multiset under this
group. The lack of repeated labels determines the order of the
ordinary columns once the representative and the matching have been
fixed. The ordinary rows are sorted by their seven-subset. The only
remaining action is therefore the stabilizer of the label set. Its
stabilizer on a solution is the permutation automorphism group of
that matrix. The recorded orders omit the redundant common sign.
HT equivalence additionally permits transposition.

- [labels.py](labels.py) groups six labels at a time by their point
  incidences. [enumerate_core.py](enumerate_core.py) uses a packed
  arithmetic sum in ten four-bit lanes to recover row labels, recurses
  on the least populated remaining $C,D$ cell, and removes complete
  orbits under the label stabilizer. It checks both full Grams for
  every H representative and for its reflection.
- [check_graph.cpp](check_graph.cpp) constructs the label sets by
  filling one position at a time, keeping only partial degree bounds.
  It tries all 54 labels for every seven-subset and computes the
  outside scalar products explicitly. Graph edges use whole-row
  Hamming distances. A greedy coloring gives a clique-size bound at
  each node. Enumeration uses neither quotas for remaining cells nor
  row-label distinctness. It checks both full Grams on every one of
  the 31,930 leaves. Each solution is minimized independently over
  the stabilizer and its fixed points are counted directly.

The two programs recover the transpose at class level by sorting the
new column labels and considering all transports to the chosen orbit
representative. Each checks that the result is an involution. The
recorded automorphism orders and class counts are

| order | 1 | 2 | 3 | 4 | 6 | 9 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|
| H-classes | 4,589 | 206 | 100 | 8 | 11 | 3 | 1 |

### Two-sided reflection

Negate the entries of the two rectangles $A\times B$ and
$B\times A$ and leave everything else fixed. Equivalently, apply
$J_4/2-I_4$ to the four special rows and the corresponding columns.
It negates each balanced four-vector, fixes constant four-vectors,
and commutes with the $B$ square $J_4-2P$ for a permutation matrix
$P$. It fixes the block indicators, so it preserves both Grams.

The integer proof in [Structure.lean](Structure.lean) checks the
signs, Gram and class sums directly. When the row multipliers on a
column block differ from those on the large block, at least one row
is constant on that block. Its contribution to the adjustment is
therefore determined by the class sums. This avoids rational matrices.

To tell some of these reflected classes apart, mark each weight-11 row
whose entries are positive at all weight-11 columns with matching
$B$ label. Here the matching pairs each special index with the unique
negative entry in the $B$ square. Ask whether a single $B$ column
is positive at every marked row. This property is invariant under H
equivalence. For representative 508, the marked row indices are
4, 6, 17, 28, and column 20 works. Neither its reflection nor the
transpose of the reflection has such a column. The decision and its
consequence for HT equivalence are checked in [Structure.lean](Structure.lean).

For the full external census, let $R$ denote this reflection and $T$
transposition. The programs check $R^2=T^2=1$ and $RT=TR$ on the
entire class table. They find respectively 54, 336 and 232 fixed
points for $R,T,RT$. Thus the number of orbits under $R$ is 2,486.
The joint orbit count is $(4918+54+336+232)/4=1385$, with 34 orbits
of size one, 260 of size two and 1,091 of size four. These orbits
refer only to the specified two transformations on H-classes.
