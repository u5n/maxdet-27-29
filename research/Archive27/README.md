# 27 阶归档、双侧刚性与行列和分类

## 可以直接核验的结论

**归档定理。** [Main.lean](Main.lean) 的 `Archive27.classify` 对清单中全部 3,868 个带编号的矩阵作出判定。零基编号 **2761** 可以写成 $XX^T$，其中 $X$ 是 27 阶符号方阵。其余 3,867 个均不可实现。只需考察单侧 Gram，排除本身对行列式大小没有前提。`classify_permuted` 允许对 Gram 的行和列同步作任意置换。

| 归档分类 | 行数 | 验证方法 |
| --- | ---: | --- |
| 未发现符合必要能量等式的列轮廓 | 1,228 | 对整个压缩网格核验模 $2^r$ 的筛选 |
| 二阶矩与所有允许的列轮廓不相容 | 2,638 | 模 31 二次型分离 |
| 编号 3198 | 1 | 每列得分非负，所需总分为 $-588$ |
| 编号 2761 | 1 | 将仓库的 27 阶见证转置并循环重排行 |

排除项中有 3,479 个标签严格超过 $198087192576$，388 个标签等于该值。原始首列存放标签的平方。标签是汇总信息，排除证明不使用标签作为行列式等式。Lean 另外证明清单索引依次为 0 到 3,867，检查的压缩格点总数为 3,030,565,200。这是压缩后的列轮廓网格大小，不能解释为搜索了同样多的完整 Gram 或符号矩阵。

**双侧刚性。** 对列乘积都为 $+1$ 的符号方阵，若行 Gram 为下述标准型的同步置换，列 Gram 也一定如此。这里的标准型把 27 个坐标分成 $7+7+7+6$，对角为 27，同一组内非对角为 3，跨组为 $-1$。证明见 [Opposite.lean](Opposite.lean) 的 `Archive27.opposite_standard` 和 [Compression.lean](Compression.lean) 的 `Archive27.Contrast.normal_form`。这一步与归档是否覆盖全局无关。

**结构分类。** 在 [Compression.lean](Compression.lean) 的 `Model Y o` 规范形内，末尾 $6\times6$ 子阵恰有 **17** 种独立行列置换类型。用全部 27 个行和及全部 27 个列和的两个多重集作有序对，恰有 **31** 种。若再允许转置对调两个多重集，恰有 **21** 种。所有类型在同一个闭四元组切换轨道内都有代表。这些数字描述特定不变量的取值数。相同行列和的矩阵是否等价，需要进一步判定。

**逐例可下载数据。** [lines.csv](lines.csv) 从 Lean 里的种子和路径直接提取 96 个符号矩阵。程序按三个三行乘积计数区分这 96 个矩阵和它们的转置，得到至少 192 个 H 类及 96 个允许转置的 HT 类。这是**外部核对**，详见下文。Lean 分别直接证明 31 个行列和有序类型与 21 个无序类型都有不等价代表。

## 结论边界

`strict_avoids_both` 证明任何绝对行列式严格大于 $13293406466724593664$ 的符号矩阵，两侧 Gram 都不能出现在这份清单中，连同步置换也不行。[Main.lean](Main.lean) 中的 `listed` 确定任何行 Gram 列入清单的符号矩阵的绝对行列式，并给出该 Gram 的标准型。

本目录没有证明任意严格改进者必然命中清单。`optimal_of_coverage` 的 `Coverage` 是显式假设。要在记录值处也得到同样的结构刚性，还须另证覆盖包含等号情形。另一个独立入口是 [ClusterBridge.lean](ClusterBridge.lean)，它把 [Order27](../Order27/) 的团结构定理接到双侧刚性上。

[模块与日志索引](logs/README.md) 区分严格编译、独立进程重放和外部核对。

## 如何重算

从仓库根目录执行以下命令复核输入和生成器。需要 Python 3、C++20、OpenMP、GMP 和 gzip。

```sh
bash research/Archive27/roundtrip.sh
```

脚本在临时目录生成 81 个数据模块、总表和统计清单，并逐字节比对。[verify_inputs.py](verify_inputs.py) 独立解析实际 Lean 字面量，从 `order27.txt.gz` 还原每个下三角并逐项比对，另用 Bareiss 消元核验 $\det G = 4^{26} k^2$。它包含五个损坏控制样本，核验 2761 的见证，并以未打包的整数运算重算 3198 的全部 212 个可行轮廓，实际得分范围为 $[0,242]$。这部分文件读写与消元检查在 Lean 外。对编码进 Lean 的矩阵，内核证明独立于这些检查。

完成基线的工具链和 Mathlib 准备后，可以从 `supplements/MaxDetLean` 执行

```sh
lake env python3 -B ../../research/check.py --group Archive27 --replay
```

若只关心结构分类，目标组可改为 `Archive27.Transpose`，这样无需先验证 3,867 个排除项。若 `Exact.Pair` 已按仓库版本编译并在 `LEAN_PATH` 上，也可以直接运行 `python3 -B research/Archive27/check.py --build --replay`。后者默认不含依赖 `Order27.ClusteredOptimum` 的桥接模块，加入 `--bridge` 可检查该桥接。支持 `--part data`、`--part theory` 以及从给定模块继续。日志中的单模块重放调用仓库提供的 LeanChecker 接口，与原编译使用相同的 Lean 内核。

## Mathematical handoff

### The finite exclusion certificates

Write $G=24I+UBU^T$, where columns of $U$ are indicator vectors for the equal rows of $G-24I$, and $L=U^TU$ is diagonal. A checked integer certificate supplies $C$ and $t>0$ satisfying

$$24C+BLC=tB.$$

Consequently $G(tI-UCU^T)=24tI$. If $G=XX^T$, every column $v$ of $P=U^TX$ satisfies $v^TCv=3t$, and $PP^T=24L+LBL$. For a second integer matrix $D$, the required sum of $v^TDv$ over the 27 columns is therefore fixed. The first group is a singleton. Global reversal of a column does not change either quadratic value, so one orientation suffices. Other coordinates range from minus the group size to plus that size in steps of two.

[Kernel.lean](Kernel.lean) defines the executable predicate. [Grid.lean](Grid.lean), [Mask.lean](Mask.lean), [Pack.lean](Pack.lean), [Polynomial.lean](Polynomial.lean), and [Profiles.lean](Profiles.lean) justify evaluating the quadratic tests with guarded bit fields in natural numbers. Each field has enough spare bits to prevent carries from altering its neighbours. A modular filter may retain extra points. It never drops a solution of the exact energy condition. [Matrix.lean](Matrix.lean) converts rejection into the unconditional Gram exclusion theorem `Archive27.Row.exclude`. The data modules rely only on the Lean prelude and the executable predicate. Their proof terms use kernel reduction.

[Extra.lean](Extra.lean) adds 22 matrices arising in the separate one-point extension analysis in [Order27](../Order27/). The same method excludes six by the energy condition and sixteen by a modular separator. They are separate auxiliary inputs, outside the main count of 3,868.

### Why the small corner is rigid

For a standard row Gram, let $F$ have three rows, each the indicator of a seven-element block minus that of the six-element block. The contrast matrix $W=FX$ satisfies

$$W^T(49I-12J)W=637(X^TX-24I).$$

The individual columns, their pairings, and their multiplicities force the opposite Gram and a common orientation. After permutations the resulting matrix $Y$ satisfies $FY=TF$ and $YF^T=F^TT$, where $T$ is the circulant with first row $(7,-1,1)$ or its transpose.

Interpret negative entries of the trailing corner as edges of a bipartite graph. Parity and the square sum of six-column sums bound the number of edges by six. A pairwise incidence identity allows at most one multiple vertex on each side, and all its neighbours must be leaves. The exceptional three-edge stars are ruled out in [NoStar.lean](NoStar.lean) via a separately constructed integral probe and its residues modulo 12. The numbers of edges at a multiple column, at a multiple row, and at neither determine the corner up to independent permutations. [Distinct.lean](Distinct.lean) also proves the orientation is rigid under any signed permutation taking one model to another.

### Seven row sums and two marks

Let $d$ be the number of negative entries in the corner. Let $e$ be the number of double rows there, and let $h$ record whether a row of sum $-17$ exists. Both $e$ and $h$ are zero or one. The multiplicities of the row sums, in the indicated order, are proved by [Frequency.lean](Frequency.lean).

| Row sum | Multiplicity |
| ---: | ---: |
| $7$ | $12-2d-e-h$ |
| $-1$ | $9+d+2e+3h$ |
| $-9$ | $d-e-3h$ |
| $-17$ | $h$ |
| $3$ | $6-d+e$ |
| $-5$ | $d-2e$ |
| $-13$ | $e$ |

The column frequencies use the transposed parameters. Let $s_i$ indicate a trailing row, $x_i$ denote its sum over the final six columns, and set $c_i=x_i+2-6s_i$. For $K=36-2d$, the sum and squared norm of $c$ are $4K-108$ and $4K-72$. A row of sum $-17$ forces $e=0$ and $3\le d\le5$. At $d=5$ a simultaneous row and column of sum $-17$ would give two incompatible linear identities. [Five.lean](Five.lean) isolates a companion row in the same block, and [Twin.lean](Twin.lean) compares the residual weighted sums at the putative column and its companion.

The upper and lower classifications meet in [LineClasses.lean](LineClasses.lean) and [Transpose.lean](Transpose.lean). The construction uses a reoriented and reordered copy of generator 9 in [R. P. Brent's order-27 ST-class collection](https://maths-people.anu.edu.au/~brent/maxdet/order27/). The [source data](https://maths-people.anu.edu.au/~brent/maxdet/order27/generators.txt) identify it as Generator 9. If the original file is available locally, the optional command `python3 -B research/Archive27/examples.py --source /path/to/generators.txt` also recomputes the normalization. No external file is needed for the default test.

The switch paths in [switches.txt](switches.txt) were found locally. They contain 95 distinct steps after sharing prefixes, with longest path length 12. Each step specifies a direction, four zero-based indices, and a choice of signs. [Switch.lean](Switch.lean) proves the reflection law, [ReflectionTest.lean](ReflectionTest.lean) validates its executable test, [Seed.lean](Seed.lean) checks the initial matrix, and [Paths.lean](Paths.lean) checks the actual chains. No assumption about the completeness of any external collection or switch search is made. These results claim neither a new global determinant record nor a classification of the complete sign matrices.

### Reading all 96 switch-path matrices

[lines.csv](lines.csv) gives the seed and the 95 internal or terminal
path matrices. The column `node` refers to the literal `w`
with the same index in [Paths.lean](Paths.lean). Index 0 refers to
[Seed.lean](Seed.lean). The column `result` is the zero-based number of
the profile theorem using that matrix, with $-1$ for an unused intermediate
node. It is followed by the five coordinates of the code, row and column
sum frequencies, six triple counts, the signed determinant and 27 row
masks. For this table, bit $j$ of mask $i$ is 1 when entry $ij$ is
**negative**, following the upstream order-27 convention.

From the repository root run

```sh
python3 -B research/Archive27/line_table.py
```

The program independently reads the Lean literals, checks both Grams,
the contrast orientation, row and column products and all 96 determinants
by fraction-free elimination. It classifies the final corner of each of
the 31 selected matrices by testing all 720 orders of its rows and sorting
the resulting columns. The table records all 17 corner types, 31 ordered
line distributions and 21 distributions after exchanging the two sides.

For a normalized matrix $Y$ and $k\in\{14,18,20\}$ let $N_k(Y)$
count unordered triples of distinct rows whose entrywise product has
exactly $k$ negative entries. Every row and column product of all the
listed matrices equals $+1$. A signed permutation equivalence between
two such matrices reduces to an unsigned permutation equivalence.
Indeed, in odd order each row sign must equal the product of the column
signs, and the reciprocal statement holds for columns. All signs are
therefore constant and cancel. This proves that the triple of counts
is an H-invariant on the normalized matrices.

On these **specific** 96 matrices and their transposes all 192 triples
are distinct. In particular none of these 96 witnesses is self-dual,
and even allowing transpose they represent 96 distinct classes. This
stronger numerical separation is external. See [lines.log](logs/lines.log).
It neither enumerates an entire switch component nor improves a known
global count of solutions.

