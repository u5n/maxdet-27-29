# 27 阶正定松弛、例外边与删除分类

本目录以 Lean 4.36.0 和补充材料锁定的 Mathlib 为基础。[Residual.lean](Residual.lean) 给出主要定理的完整名称。全称结论和有条件的分类应分开核对。

## 先看能推出什么

记 $R=198087192576$，$k=|\det X|/2^{26}$。用 $g(27)$ 表示所有 27 阶符号方阵的 $k$ 的最大值。本目录与上游见证合在一起给出

$$
198087192576\le g(27)\le 203133168717.
$$

Lean 上界 [PairBound.upper](Residual.lean) 不假设存档完备性。下界来自上游 `Exact.attained27`。**本目录没有证明全局等号。** Lean 中的上界与 Tamura 记录的差值为 5,045,976,141。更重要的进展是确定了松弛问题连续三个限制下的极值和等号结构，并把所有能删一个点化为团的候选处理到记录阈值。

- 若 $X$ 已规范化，$k\ge R$，并且行 Gram 或列 Gram 至少一侧删一个顶点后是若干不交团，则 $k=R$，两侧都可同步置换为 $6+7+7+7$ 的标准 Gram。逆向也成立。见 [Four.deletion_iff](Deletion.lean)。
- 若 $G$ 是 27 阶正定松弛矩阵且 $\det G\ge4^{26}R^2$，每个非对角元属于 $\{-5,-1,3,7\}$，至多**一对**无序顶点取 $-5$ 或 $7$。论文命题 2.2 给出的上限为两对。这里允许 $G$ 没有符号分解，也不要求其行列式是平方数。见 [High.at_most_one](OneException.lean) 及 [High.entries](Correction.lean)。
- 若 $G$ 有 $-5$ 或 $7$，相应的正定松弛最大值分别为 $40420537762168229068800$ 和 $40117198483591004160000$，单位为 $4^{26}$。两者都构造了达到界的正定矩阵。对符号候选，相应的 $k$ 上限是 $201048595523$ 和 $200292781905$。见 [exceptional_extremum](Witnesses.lean) 及 [candidate_exception_bounds](Single.lean)。
- 对任意 $n=4h+3$、$h\ge1$，本目录还证明了所有满阶松弛极值、等号分拆及低于 511 阶的严格性。后者只要求 $G$ 有同阶有理方阵分解 $G=XX^T$。这条必要条件没有断言 511 阶存在取等号的符号矩阵。

## 仍待排除的对象

[Residual.lean](Residual.lean) 中的 `Order27.optimal_iff_empty` 在 Lean 里把总目标写为

```lean
Exact.Optimal 27 13293406466724593664 ↔
  ¬ ∃ (X : Exact.Sq 27) (k : ℕ), Order27.Residual X k
```

这是等价归约。右端的空集断言仍未证明。`Order27.optimal_if_empty` 只接收这一个假设。若有更优矩阵，规范化其行列符号。由此得到 $R<k\le203133168717$，并对 $X$ 和 $X^T$ 分别证明如下必要条件。

- `Exact.Candidate`、`Exact.Safe` 及对应方向的 `Exact.Match` 成立。
- 至多有一对例外边。若有 $-5$ 或 $7$，则分别适用更小的上界。
- 不能删除一个下标使 Gram 成团，且不能由原始归档的 3,868 行按 `Archive27.Listed` 表示。


## 逐层极值

[Relax](Relaxation.lean) 表示有理对称正定矩阵，主对角等于给定整数 $n$，非对角元是模 4 余 $-1$ 的整数。对 27 阶情形，写 $D(G)=\det G/4^{26}$。[Clustered](Clusters.lean) 要求非对角元仅为 $-1,3$，并且 3 边是若干不交完全图的并，允许孤立点。每次删除一个顶点时去掉相应的行和列。$d$ 是得到团结构需要删除的最少顶点数。

| 约束 | $D(G)$ 的精确最大值 | 等号结构 | Lean 入口 |
|---|---:|---|---|
| 全部 | 41939062234274385100800 | $5,5,5,4,4,4$ | [extremum27](Extremum.lean)、[summit_classification](Upper.lean) |
| $d\ge1$ | 41723763250933876654080 | 在一个四点团中少一条边 | [Extensions.nonclustered_extremum](Sharp.lean) |
| $d\ge2$ | 41498502183737125502976 | 在两个不同的四点团中各少一条边 | [Duo.deep_extremum](DuoGlobal.lean) |
| $d\ge3$ | 41263084233164281872384 | 三个四点团各少一条边 | [Tri.deep_extremum](Residual.lean) |

“少一条边”表示把一对对称的 3 改成 $-1$。所有等号描述都允许同步置换。表中后三条分别以“不是团结构”“没有一次删除得到团结构”“没有两次删除得到团结构”写入 Lean。显式矩阵、正定性、行列式、删除障碍分列于 [Punctured](Punctured.lean)、[DuoWitness](DuoWitness.lean)、[TriWitness](TriWitness.lean)、[TriObstruction](TriObstruction.lean)。

核心步骤 [Extensions.one_step](Repair.lean) 表明，达到记录阈值的非团松弛可在保留某个 26 阶主块的前提下严格提高行列式。因而在某个删除约束之外取极大值，更优的矩阵必落入该约束。再删去这次改动涉及的一个顶点，就得到小一阶的团核心。这个论证仅用于取得相应最大值，不能把每个原始输入都替换为同一个最优形状。

[Frontier.lean](Frontier.lean) 把这一点推广到**任意删除层**。对所有 $r\ge1$，在达到记录阈值的正定松弛中，$d\ge r$ 的行列式上界等价于 $d=r$ 的同一上界。满足 $d>r$ 时必严格小于该界。若 $d=r$ 的高值层为空，则所有高值松弛都满足 $d<r$。对应入口为 `Order27.Frontier.maximize`、`cap_iff`、`strict` 和 `all_within_iff`。这些结论没有要求松弛可分解为符号 Gram。

## 有限核验如何接到矩阵

1. [Extremum.lean](Extremum.lean) 把论文引理 2.1 证明为所有上界的等价命题，覆盖 $0\le j\le4h+3$、$h>0$。先建立有限极大值，再证明极大点只有团结构，并把每个正整数分拆反向实现为正定矩阵。对角 27、阶数 25 时，归一化极值为 $1036520917757853696000$。
2. [High.lean](High.lean) 用秩一降阶和有理 Hadamard 界控制混合二次型。[Exceptions.lean](Exceptions.lean) 得到两对上限。[FixedCorners.lean](FixedCorners.lean) 在固定例外端点的条件下把剩余块化为团。对 23、24、25 个点的分拆进行确切筛选，排除两条共享端点及两条不相交的例外边。
3. [ClusteredOptimum.lean](ClusteredOptimum.lean) 覆盖阈值以上的七种平方分拆。用正有理二次型的三进不变量排除其中六种。证明从赋值和二元对角变换开始，无需外部二次型判定器。
4. 面对 26 阶团核心，[FourSearch.lean](FourSearch.lean) 为每个团记录 3、$-5$、7 三种符号的次数，剩余数目即 $-1$ 的次数。通过同阶团排序、精确 Schur 公式、平方及局部不变量，得到 68 种标签。[CheckedWalk.lean](CheckedWalk.lean) 拼合 31 个分片共 152 个叶子。[AllCertified.lean](AllCertified.lean) 把其中两项对应到目标，41 项对应到原归档中的 40 个编号，25 项对应到另 22 个矩阵。用 [Archive27](../Archive27/README.md) 的列轮廓证书逐个排除。此处只用具体编号的证明，无须假设整个归档已覆盖所有候选。
5. 在 25 阶团核心上，两条普通列的联合信息可用四种字母 $2y-x$ 无损表示。[DuoChecked.lean](DuoChecked.lean) 和 [DuoColors.lean](DuoColors.lean) 验证第二层极值需要的 19 种标签。在 24 阶团核心上，[TriChecked.lean.inc](TriChecked.lean.inc) 及 [TriColors.lean.inc](TriColors.lean.inc) 通过单列上界、两列主子式和三列行列式的凝聚恒等式进行筛选。144 个两列着色证书排除能再删一点得到团结构的分支。
6. 要把第三层转为符号矩阵的无条件上界，还需处理 $d\le2$ 的情形。[PairChecked.lean](PairChecked.lean) 在第三层阈值对 25 阶核心重新检查平方，除了可归入一次删除的情形，留下 12 个有序标签。[PairExcluded.lean](PairExcluded.lean) 逐一用列轮廓证书排除。第三层的等号值自身并非平方，由此得到 [PairBound.below](Residual.lean)。

## 满阶 Ehlich 界

[BalanceFinal.lean](BalanceFinal.lean) 证明满阶最大值只在尽量均匀的分拆取得，每个分量大小相差至多一。7 阶为五块，11 阶五块和六块并列，15 到 59 阶为六块，从 63 阶起为七块。[BalanceRigid.lean](BalanceRigid.lean) 处理平衡变换取等号时的退化，[BalanceSeven.lean](BalanceSeven.lean) 证明至多七块。[BalancePeriod.lean](BalancePeriod.lean) 及 [BalanceCert.lean](BalanceCert.lean) 对 $h\ge15$ 的 147 个剩余类作多项式系数比较，覆盖无限多个阶数。

[LocalStrict.lean](LocalStrict.lean) 验证所有 $1\le h\le126$ 的实际离散最大值。只有 91、147、399 阶为平方数，分别由模 11、3、11 的局部字符排除有理分解。[SmoothValue.lean](SmoothValue.lean) 给出 $h\ge15$ 的等分表达式

$$
4^{4h+2} h^{4h-4}\left(h+\frac n7\right)^6\left(4h-\frac{3n}{7}\right).
$$

离散松弛上界与该表达式相等当且仅当 $7\mid n$。若有理 Gram 达到它，[SmoothCohn.lean](SmoothCohn.lean) 进一步给出 $n=112t^2\pm28t+7$ 的必要条件。文献归属及范围见 [英文交接](HANDOFF.md)。

## 证明文件的组织

为减少 Mathlib 的反复加载，末端的两个自动生成片段以独立的 `TriChecked.lean.inc` 和 `TriColors.lean.inc` 保存。它们的声明逐字写入 [Residual.lean](Residual.lean) 顶部的标记区间。复现脚本检查两个独立文件与再生成结果逐字节相同，且标记区间与生成的声明完全一致。Lean 直接编译整份 `Residual.lean`，不需要运行预处理器。其余已编译的 218 个模块均保持独立。

## 非 Lean 附录

以下三组结果不参与上面的编译和内核重放。外部程序均保留源码和实际核验记录。

### 逆二次型与特征向量

[逆二次型与正则 Gram](REGULAR.md) 给出一条与归档覆盖无关的额外排除路线。该论证结合已编译的例外边界、一次删除分类、积分估计和有限图枚举。对达到记录阈值的规范化符号矩阵，两个 Gram $G$ 都满足 $27/25<\mathbf1^TG^{-1}\mathbf1<3$。因此原矩阵和转置均不可能将某个符号向量映到各坐标绝对值相等的向量。另外，两个 Gram 各自都不可能存在符号特征向量。图枚举中达到阈值的九种候选归一化行列式均不为平方数。该部分是书面证明加[精确 Python 核验](regular_check.py)，见[核验输出](logs/regular-check.log)，没有完成 Lean 形式化。它不参与上述 Lean 证明。

### 更深的删除层

[更深的删除层](deeper/README.md) 采用另一次**未形式化**的精确枚举。它利用已证明的一般删除层定理、例外上界与归档逐矩阵排除，并在 Lean 外得到下列结果。

| 约束 | $D(G)$ 的精确最大值 | 三个四点团中分别少几条互不相交的边 |
|---|---:|---|
| $d\ge4$ | 41008724608407416340480 | $2,1,1$ |
| $d\ge5$ | 40745658448315621785600 | $2,2,1$ |
| $d\ge6$ | 40473741836494213632000 | $2,2,2$ |

三个五点团都保持不变。等号结构各自只差同步置换。第四层已经出现四边形，继续在未改动的五点团中删一条边的方案次于它。相反，在整个记录阈值上，构造的 $d=10$ 非平方例子表明不能把归档中的最大删除距离 8 外推给正定松弛。

此外，所有规范化符号矩阵在 $k\ge R$ 时，两侧 Gram 都不可能有 $d=2$。因此前文关于一次删除的等号结论在这份外部论证中可放宽至**任一侧至多两次删除**。在第六层极值的更高阈值上再排除 $d=3,4,5$ 的平方候选，得到外部上界 $k\le201180868465$。在 1,942 个需要判定的平方表示中，1,413 个有局部素数障碍，529 个有匹配至已排除归档编号的显式置换。这个上界和第二层的完整排除仍需把枚举覆盖、置换与局部检验接入 Lean，不能计入上面的 Lean 区间。另列出 99 个归档编号到更早编号的置换，不影响原始 3,868 个编号的逐项判定。见[完整核验输出](deeper/check.log)、[平方候选索引](deeper/coverage.tsv)、[重复编号](deeper/repetitions.tsv)。

### 任何更优者的两侧都有诱导四点路径

[无诱导四点路径图的递归分解与核验](deeper/COGRAPHS.md) 给出另一条独立的**非 Lean** 结构结论。任取规范化且 $k\ge R$ 的符号矩阵。只把 Gram 中的 3 当作边，$-5,-1,7$ 均视为非边。若任一侧不含诱导四点路径 $P_4$，则 $k=R$，两侧 Gram 都是 $6+7+7+7$ 标准型。特别地，任何严格更优者的行、列两侧都必须各找得到四点，使这四点之间的三条 3 边恰好形成一条路径。两侧的四点可不同。

证明中，高值松弛的唯一可能例外项改为 $-1$ 后行列式必升高，且不改变 3 边。无诱导 $P_4$ 的图可由单点经不交并、完全联结递归生成。记录每个子图的两个行列式参数，分别计算该子图能取得的最优值及把它嵌入余下图时可能达到的上界。两个方向都只需逐项比较有理线性函数。完整枚举得到 1,682,319 个高值普通图同构类及 995,512 个带例外边的高值表示。后者可能重复。在 564 个平方表示中，471 个有局部素数障碍，92 个由已排除的归档条目覆盖，1 个正是目标。见[程序](deeper/cographs.py)、[日志](deeper/cograph-check.log)、[全部平方三角项](deeper/cograph-squares.tsv)和[每层极值](deeper/cograph-maxima.tsv)。

外部核对可先运行 [review.py](deeper/review.py)。它独立读取删除层的[1,942 个三角项](deeper/triangles.tsv)和上述 564 个表示，按倒序作有理消元，重算全部素数障碍或逐项检查置换，另验 99 条重复编号和 11 个无诱导四点路径的普通极值矩阵。见[复核记录](deeper/review.log)。它检查已提供的末端数据，未检查枚举树剪去的其余部分。

## 复现和限制

[时间记录](TIMELINE.md) 将 Lean 编译、第二次内核重放和外部程序分开列出。

先准备补充材料的 Lean 4.36.0 及其锁定依赖。在仓库根目录运行数据重算，随后进入补充项目运行统一驱动。

```sh
python -B research/Order27/verify.py --histogram --generate
python -B research/Order27/regular_check.py
python -B research/Order27/deeper/verify.py
python -B research/Order27/deeper/cographs.py
python -B research/Order27/deeper/review.py
cd supplements/MaxDetLean
lake env python -B ../../research/check.py --group Order27 --replay
```

若每个模块都重载 Mathlib 耗时很长，可在同一目录选择下列成组重放。每组共用一个外部导入环境，内核逐模块重放。若基础环境已导入待验证的目标，该组会失败。

```sh
lake env python -B ../../research/check.py --group Order27
for group in ../../research/Order27/logs/replay/*.txt
do
    lake env python -B ../../research/replay_batch.py --modules "$group" || exit 1
done
```

[严格编译日志](logs/build.log) 逐项列出 219 个成功模块，并标明[成组独立内核重放](logs/replay/) 覆盖了其中 219 个。上面的分组命令只重放已有清单，不会自动补入其他模块。[直接输出](logs/axioms.log) 包含 82 项 `#print axioms`。此外，[导出元数据核对](logs/exported.log) 读取 Lean 4.36.0 在生成对象文件时保存的公理依赖，检查 4955 条记录，列出 82 个重点名称，与前述 82 项逐一核对相符。仅出现标准三公理的子集。另有 8 个私有辅助常量没有独立导出项，日志单独列名。这项核对既不启动新的 Lean 进程，也不替代内核重放。完成统一编译后可在仓库根目录另行复查，脚本限定于这里的 64 位 Linux 锁定版本。

```sh
python -B research/Order27/exported_axioms.py research/.build \
    --modules research/Order27/logs/compiled.txt \
    --compare research/Order27/logs/axioms.log \
    --select $(cat research/Order27/logs/selected.txt)
```

上面的外部枚举和 Lean 编译可分开运行。Lean 验证不依赖这些 Python 程序。生成器需要 Python 3.10 或更高版本、C++20、OpenMP、GMP。首个脚本省略 `--generate` 时可仅使用 Python。更多删除层的外部检查仍要求 C++20。已提供全部 Lean 文件，编译并不要求运行生成器。对编译进 Lean 的 95 个生成文件，分片和证明树规模由 Python 选择，对应的逻辑分支仍在 Lean 核中验证。独立重算记录见 [verify.log](logs/verify.log)。

外部诊断在 3,868 行原归档上求得 $d=0,1,\ldots,8$ 对应的行数依次为 $1,40,401,1248,1369,636,125,44,4$。这是带编号归档上、Lean 之外的统计，不能把它当作全局分类。特别是一次删除只覆盖其中 41 行。在 Lean 内仍需证明所有更优者必落入已排除的类，或直接排除两侧都不能一次删除化为团的剩余情形。若采用本目录的外部论证，剩余者还须满足两侧各有诱导四点路径、两侧的删除距离均至少为 3、$R<k\le201180868465$。对记录值的完整等号分类也要另证这一覆盖。
