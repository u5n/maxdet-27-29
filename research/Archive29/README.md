# Order 29 · single-Gram exclusions and the Solomon frame

## 结论与范围

本目录包括单侧 Gram 清单排除、五类叶子的归约、Solomon 型固定 Gram
的 [18 阶核心研究](Census/README.md)，另有 [六类证明](../Six29/Reject.lean)
的证书生成脚本。下列各部分的证明范围不同。

### 外部清单

[Extra.lean](Extra.lean) 中的 `Archive29.combined_refuted` 和
`combined_refuted_permuted` 排除 `Archive29.combined` 中的 1,994 个
29 阶 Gram 条目，包括其任意同时行列置换。输入为一个任意符号方阵。
不要求预先规范化，不要求给出另一侧 Gram，不要求行列式阈值。条目的
零基编号由 `combined_distinct` 证明互异。编号互异不蕴涵置换类互异。

这些定理只涉及指定清单。其它候选行的证明见
[Catalogue29](../Catalogue29/)。生成器在某一阈值以上的全覆盖需要另证。
这一目录中的排除定理本身不能推出 29 阶全局值。

| 来源 | 行数 | 证据 |
| --- | ---: | --- |
| [selection.csv](selection.csv) | 1,988 | [Main.lean](Main.lean) 中 5 行无可行列轮廓，1,983 行有模 31 分离证书 |
| 856494、865387、864752、866461 | 4 | 整数非负二次型，所需总分依次为 −748、−18、−644、−58 |
| 808841、858226 | 2 | 另两份模 31 分离证书 |

`selection.csv` 第一列是 `order29.txt.gz` 中原始全局行号，第二列记录
外部初筛的局部序号。每条矩阵各坐标次序与原输入一致。基础 1,988 行的
候选格点数为 99,695,870。第 5、18、103805、1062988 行分别按第二组的
轮廓坐标分成 5、7、5、3 片，以减小单次内核归约所需的内存。

## Mathematical handoff

The signed profile method extends [Archive27](../Archive27/) with a variable
shift. Write `G = d I + U B Uᵀ` and `L = UᵀU`. An integral certificate
checks `d C + B L C = t B`, with positive `d` and `t`. If
`G = X Xᵀ`, each column `v` of `UᵀX` satisfies
`vᵀ C v = (29 − d)t`, and the sum of the outer products is `d L + L B L`.
A linear functional on this second moment gives a quadratic form on each
column. Its values must add to a prescribed total.

The normal shift is 28. The last original row, index 1062988, uses 32 to
compress eleven pairs with mutual entry −3. Here the necessary energy is
`−3t`. The base set uses the same guarded packed computation as order 27.
Tiling fixes one free coordinate at a time, with a proof that every
eligible profile still appears. For the four integer inequalities, the
constant term of a proposed separating form is folded into the square of
the singleton coordinate. The kernel checks an absolute score bound
of 16,384 and the sign of every retained score modulo 32,768. An integer
in the allowed magnitude range with residue strictly below 16,384 cannot
be negative.

[extras.py](extras.py) verifies these four rounded and corrected integer
separators and the two modular certificates by independent scalar arithmetic.
The four profile counts are 90, 68, 47, 29. The final two counts are 9 and 3.
These counts are external diagnostics. The Lean proofs use only checked
identities and necessary profile tests.

[模块与日志索引](logs/README.md) 区分逐份严格编译、另起进程重放和外部核对。
[Solomon 专题](Census/README.md) 另给出固定 Gram 的外部普查和
[对称代表细分](Packed/README.md)。外部普查数没有作为 Lean 定理使用。

## Reproduction

From the repository root, with C++20, OpenMP, GMP headers and Python 3.11+
available, run

```sh
bash research/Archive29/roundtrip.sh
```

The script authenticates the compressed file by its fixed SHA-256,
reads all selected triangles, recomputes the scaled determinants by
integer elimination, exercises six negative controls, rebuilds the 42
data modules, the concatenated list and the CSV in a temporary directory,
then compares the sources byte for byte. The last six records are also
reconstructed. The comparison to gzip bytes is external to Lean.

From the research directory, with the pinned Lean 4.36.0 and
`Exact.Pair`, `Archive27.Kernel`, `Archive27.Profiles`, `Types29.Equality` and their imports
built on `LEAN_PATH`, run

```sh
python3 -B Archive29/check.py --build --replay
```

Use `--part archive` for only the first 50 modules, without `Types29.Equality`.
Use `--part census` for the remaining modules if their dependencies are available.
The script uses one process per module. Build mode treats warnings as
errors. Replay mode invokes the upstream [Closure/check.py](../../supplements/Closure/check.py)
wrapper around Lean's own `replayFromImports`, using the same trusted
kernel in a fresh process. Use `--dest` to specify a shared build directory.
Use `--from-module Data.P010` only when the skipped objects are already
available. The checked-in certificate sources are sufficient for the
Lean pass, so the archive and the C++ generator are needed only for the
external input audit.

## Four terminals of the five-class reduction

[FiveAlgebra](FiveAlgebra.lean) specializes the exact pairing and second
moment identities to $G=28I+U C U^{\mathsf T}$ with five equal-row
classes in $G-28I$. It verifies the equation
$(28I+C\operatorname{diag}(s))Q=tC$ on small matrices, so the
class-sum vector $v$ of every actual column obeys $v^{\mathsf T}Qv=t$.
For each of three terminal shapes, [FiveReject](FiveReject.lean)
checks all possible progressions of the class sums. A homogeneous
linear equation holds throughout each shell. Multiplying that equation
by the first coordinate and summing over columns contradicts the
prescribed moments. These are `Types29.reject323`, `reject335` and
`reject328`. The subscripts refer to the terminal constants in
[Basic](../Types29/Basic.lean).

For the fourth shape [SolomonValues](SolomonValues.lean) finds that
every column with positive product has one of the five specified
vectors. [Solomon](Solomon.lean) proves the reverse incidence pattern
and the exact class sizes. In particular the opposite Gram again has
the same model, up to column signs and permutation. The remaining
argument and the independent external enumeration are documented in
[Census/README.md](Census/README.md). For the connection to a
five-class upper bound see [Types29](../Types29/).

## Forty-one terminals of the six-class reduction

[Six29/ShellAlgebra](../Six29/ShellAlgebra.lean) and
[Six29/Shell](../Six29/Shell.lean) use the corresponding identities in
six coordinates. Here the last class always has size one. Each column
can therefore be negated, if necessary, to put its last class sum
at one. Both quadratic forms are unchanged. On 69,784 oriented grid
points across the 41 cases, Lean checks implications of the form

$$
v^{\mathsf T}Qv=t\quad\Longrightarrow\quad v^{\mathsf T}Dv=0.
$$

Summing over columns then contradicts the required nonzero value of
$\sum_{i,j}D_{ij}(28s_i\delta_{ij}+s_i C_{ij}s_j)$. The matrix $D$
need not be symmetric. The search for $D$ uses rational row reduction
in Python. Only the resulting integer identities and exhaustive tests
enter the Lean proofs. Each leaf exposes a theorem
`Six29.reject00` through `Six29.reject40` importing
[Six29/Reject](../Six29/Reject.lean).

Regenerate these certificates in memory and compare the emitted
Lean source with the checked-in files by running the following command
from the repository root. It needs only the Python standard library.

```sh
python3 -B research/Archive29/six.py
```

The six-class proofs are compiled through the repository-wide
[research checker](../check.py).
