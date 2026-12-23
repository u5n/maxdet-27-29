# 27 阶和 29 阶最大行列式的 Lean 4 证明进度

**两条 Split 已经证明。两条全量 Replay 仍未证明。** 本包不主张已在 Lean 中确定两个最大值。主入口为 [Final.lean](Final.lean) 和 [Vanishing.lean](Vanishing.lean)。实测输出附在本文末尾。

## 已证明的全局结论

令 $g(n)$ 是所有 $n$ 阶符号矩阵 $X$ 的 $|\det X|/2^{n-1}$ 的最大值。下表的两端都是整数，适用于全部符号矩阵。上界指本工程已在内核验证的界，不对外部文献的强弱或优先权作判断。

| $n$ | 可达到的 $g(n)$ 下界 | 上一版 Lean 上界 | 本版 Lean 上界 | 定理 |
|---|---:|---:|---:|---|
| 27 | 198087192576 | 308234319090 | 252500463604 | `Exact.Flat.global27` |
| 29 | 4429211904320 | 5870798230210 | 5046634155845 | `Exact.Flat.global29` |

[Border.lean](Border.lean) 对非对角元恒为 $a$ 的 $m$ 阶主子矩阵使用 $p=n-a$ 和 $b=p+am$。其行列式 $V$ 满足 $pV=bp^m$。增添一行一列时，令 $u$ 为新行在这个块上的和，$v$ 为平方和，得到精确等式

$$p b V'=V(p b n-bv+a u^2).$$

[Layout.lean](Layout.lean) 在 $a=-1$ 或 $1$ 下选择最大的这种块，分别处理没有基准边和整个矩阵都是该块的情形。[Sharper.lean](Sharper.lean) 用完成平方、柯西不等式和模 4 约束控制其余行。[Final.lean](Final.lean) 再作一次计数。对每个块内顶点，至多选取一个只在该处偏离基准且偏离后的内积绝对值至多为 3 的外部行。若还有一行同样只在这一处偏离，它与所选行的内积必然偏离基准，否则会构造出更大的常值块。因此剩余的每一行，或有内积的绝对值至少为 5，或有两个内积的绝对值至少为 3，而这两个参照行的相互内积绝对值至多为 3。对最多 $m$ 个代表与其余行分别估计增量，所得界与原平方项界取较小者。每个块大小和代表数量都用整数乘幂比较。

* 27 阶中，若规范化后的 Gram 矩阵满足候选条件，且 $k>198087192576$，任何两两内积为 $-1$ 的行集至多含 18 行。这是 `Exact.Flat.layout27`。
* 29 阶中，若 28 行两两内积为 1，则在一般候选条件下 $7^{13}\mid k$ 且 $k\le 4941339530757$，其中 $k=|\det X|/2^{28}$。见 `Exact.Flat.border28`。
* 对后一个分支，[Panel.lean](Panel.lean) 进一步使用符号约束。设 $Y$ 由这 28 行组成，$c$ 为列和向量，$D=1568I-56Y^\mathsf{T}Y+cc^\mathsf{T}$。行列式非零时，$YD=0$ 且 $D$ 秩至多为一。由 $D_{jj}=c_j^2$、$\sum c_j^2=1568$ 和模 4 的列关系证明 $\sum |c_j|\le183$。若 $x$ 是余下的行，则 $16k^2=7^{26}xD x^\mathsf{T}\le7^{26}\cdot183^2$。整除条件把上界降为 $45\cdot7^{13}=4360005468315$，小于纪录。`Exact.Panel.excludes` 因此排除整个分支，转置后同样适用。

## 覆盖证明与待决等式

`Exact.Final.split27` 和 `Exact.Final.split29` 采用基础包里原有的 `Exact.Split` 定义、原阈值、原上限及 `removed27`、`removed29`。对应清单是 `Exact.Final.list27` 和 `Exact.Final.list29`。

[Bareiss.lean](Bareiss.lean) 至 [Split.lean](Split.lean) 实现另一种有限枚举。正定主子式的递推和置换保持性保证每个候选都能沿最大单点删除链倒序生成。新行依次检验余数范围、部分 Schur 补界、单点删除极值、平方及行列式范围。该证明允许冗余矩阵和重复编号。**它没有证明原始压缩清单与 Lean 清单相等，也没有把两次外部枚举的吻合当作公理。**

[Scale.lean](Scale.lean) 证明每一项的行列式和缩放逆矩阵乘积。[Meet.lean](Meet.lean)、[Support.lean](Support.lean) 和 [Pairs.lean](Pairs.lean) 将列符号分半，用投影同余查找配对，再逐项检查原始条件。哈希索引按 $k$ 和二至四次幂的迹分组，仍检查自配对与两个方向。新生成清单上配对判定的等价定理为 `Exact.Final.replay27_iff` 和 `Exact.Final.replay29_iff`。

另一路径仅在确认来自符号矩阵之后再剔除已证不可能的行和列。它使用 `need27` 和 `need29`。这条路径已经证明足以推出最优性，剩下的目标严格为

```lean
Exact.Tree.testPairs Exact.Final.need27 = true
Exact.Tree.testPairs Exact.Final.need29 = true
```

它们分别等价于这两份缩减清单的 `Replay`。`Exact.Final.if_checked27` 和 `Exact.Final.if_checked29` 各有一个尚未消去的参数。即使证明了上述等式，也应当区分缩减清单和原始 `list27`、`list29` 上的 `Replay`。

## 内核已核验的搜索分支

[Final.lean](Final.lean) 中的 `Exact.Blocks.exact_blocks` 只要求所有分支合在一起覆盖清单，不要求不同分支互斥。对任意两个分支 $C_i,C_j$ 检查 `testPairs (C i ++ C j)`，这个检查同时包含两个方向。若所有 $i\le j$ 都通过，缩放逆矩阵的唯一性保证各分支的结论可以合并。这个条件与全量 `Replay` 等价。

[Vanishing.lean](Vanishing.lean) 中的 `Exact.Light` 避免在每个消元步骤展开整个矩阵，按需计算所访问的元素。它与早先的数组实现逐层相等。内核已经核定第三层的列表长度，并证明以下分支为空。编号从零开始，`b` 表示原始第三层编号，`jobs` 是第一次删除空分支后的新编号。

| 阶数 | 第三层根数 | 已证为空的分支 | 余下的根 | 最后的判定 |
|---|---:|---|---|---|
| 27 | 5 | `b27 0`、`jobs27 0` | 原编号 2、3、4 | `rest27` 三个分支，两两合并并含自身共六组 |
| 29 | 4 | `b29 3`、`jobs29 1`、`jobs29 2` | 原编号 0 | `jobs29 0` 一组 |

在 `Exact.Light.remaining27` 和 `Exact.Light.remaining29` 中，所有这些删除都已证明保持所需的 `Replay`。对应的两个条件定理为

```lean
Exact.Light.reduce27 (h : Exact.Blocks.Checked Exact.Light.rest27) :
  Exact.Optimal 27 13293406466724593664
Exact.Light.reduce29 (h : Exact.Tree.testPairs (Exact.Light.jobs29 0) = true) :
  Exact.Optimal 29 1188957517256767569920
```

六组和一组是需要核验的分支组合数，不能据此推算剩余的矩阵数、计算时间或完成比例。即使一个分支只有一个根，下面仍可有大量矩阵。

## 八个有独立列证书的代表

[Congruence.lean](Congruence.lean) 以 $GK=4 k^2 I$ 和符号列条件 $v^\mathsf{T}Kv=4k^2$ 为起点。在这一层上证明所有 $v^\mathsf{T}(G^2+bG)v$ 都与 $z$ 模 $d$ 同余。模数为零表示精确相等。若另一矩阵 $H$ 能配对，列条件与迹条件会迫使

$$d\mid nz-\operatorname{tr}(G^3)-b\operatorname{tr}(G^2).$$

八份证书都核实了这一整除不成立。[Quadratic.lean](Quadratic.lean) 证明分组变量覆盖所有符号列。[Certificate.lean](Certificate.lean) 核验三角乘子、矩阵元素和分组。[Wide27.lean](Wide27.lean) 与 [Wide29.lean](Wide29.lean) 含具体证书，全部由 `decide +kernel` 处理。[Orbits.lean](Orbits.lean) 证明同时置换行列仍可排除，且对方矩阵无需在该批中。

| 阶数 | 原存档从零开始的行号 | 完整的局部 Replay 定理 |
|---|---|---|
| 27 | 1557, 1576 | `Exact.Quadratic.batchReplay27` |
| 29 | 866783, 866823, 866848, 866851, 866869, 866871 | `Exact.Quadratic.batchReplay29` |

这八项在旧的 619 项和 512 项之外。独立脚本核对原存档的每个矩阵元素，并以整数 Bareiss 消元核对行列式。原存档严格超过纪录的行数分别是 3479 和 1062989。该数不等于新的 Lean 枚举大小。八个代表也不能代替对剩余有序配对的检查。`Final.mark` 只匹配给定编号，`Final.rest27` 和 `Final.rest29` 另提供对全部置换的排除定理。

## 逐层合并的另一条覆盖证明

为估计重复编号的影响，`check.py --inputs` 对原存档中两个样本作独立计数。将可以逐对互换的行列归为一类，以每类的剩余数量为状态，计算每次单点删除都让剩余行列式最大的类别序列数。各个状态的行列式由常值块的压缩矩阵和类内零和子空间上的特征值计算。再除以保持类大小和块间数值的类别置换数，得到不同的有序矩阵数。类序列都用到了所有类，所以这些置换自由作用。脚本用原矩阵的 Bareiss 行列式核对初始值。

| 阶数 | 样本行号（起于零） | 只施加上述删除规则所得的不同有序矩阵数 |
|---|---:|---:|
| 27 | 573 | 6,449,725,440,000 |
| 29 | 15000 | 2,346,549,004,800 |

这两个样本的计数来自外部计算，没有计入其他筛选，不能用作 Lean 清单总长度或运行时间估计。

[Vanishing.lean](Vanishing.lean) 末段的 `Exact.Quotient` 在每一层根据各行的内积分布、相邻行的加权统计以及与已选行的内积来确定一次置换。只有同时重排行列后的整张矩阵逐项相等才合并。`List.eraseDups` 按完整矩阵相等去重。未证明同构矩阵必然合并，最多会保留多份。`route_complete` 证明每条合格的生成路径都能保留一个代表。`split27`、`split29` 证明这条路径对应的清单覆盖所有候选。`if_checked27` 和 `if_checked29` 仍要求各自过滤后的清单通过配对检验。这两张清单独立于 `Light.rest27`、`Light.jobs29`。

`mapped_eq` 和 `merge_eq` 证明缓存置换下标不改变结果。第三层和第四层的实测如下。箭头左侧是上一层保留代表产生的全部子项数，右侧是当前层合并后的代表数。未逐层归并的第四层有 20 和 14 项。

| 阶数 | 第三层 | 第四层 |
|---|---:|---:|
| 27 | 5 → 4 | 15 → 10 |
| 29 | 4 → 3 | 11 → 6 |

大阶的逐层统计只测到第四层。3、5、7、9 阶的对照已跑完整棵树。普通求值的统计和内核中已证明的结论分别记录。

### 内核可归约的配对检查

在 3 阶和 5 阶测试中，直接用内核计算的哈希操作会停止归约，普通运行能获得结果。因此内核检查先用 `Exact.Direct.equivalent` 把 `Tree.testPairs L` 改写为 `Exact.Direct.pairs L`。对任意清单，`lookup` 证明投影索引返回的符号半列恰好等于按投影值过滤的列表，且顺序相同。对每个有序矩阵对则直接比较 $k$ 和三项迹，再按原定义检验配对。两项替换都不需要额外前提。逐一比较的代价仍可能很高。

`Exact.Quotient.positive3` 和 `positive5` 在阈值 0 和 2 下用内核证明 `testPairs = false`，说明确有能通过检查的配对。`empty5` 在阈值 3 下证明 `testPairs = true`。它们在编译中使用 `decide +kernel`。3、5、7、9 阶的运行结果中，`count` 是终端清单长度，`result=true` 表示所有配对均已排除，空清单也满足这个条件。

## 复现

将本目录和原 [MaxDetLean](../MaxDetLean/RESULT.md) 放在同一个父目录下。基础压缩包 `MaxDetLean.zip` 的 SHA-256 为 `dfc85e33036eb1b7f4cfe15272caa969e8e5ab183e0166b6b9c28bfb6ee3d92b`。编译使用 Lean 4.36.0 和基础工程锁定的 Mathlib 版本。核对脚本仅用 Python 标准库。本次使用本地缓存的相同工具链及依赖，分批编译与重放。

在已具备依赖的 MaxDetLean 目录中执行以下命令。清单核对、编译和重放均从本地源码开始，编译产物写入父目录下的 `.local/closure/rebuild`。

```sh
lake env python -B ../Closure/check.py --inputs --replay --controls --layers
```

脚本用严格警告模式编译 10 个基础模块和 22 个新增模块。内核重放沿用所安装 LeanChecker 的 `replayFromImports`，在 Windows 上每个模块启动一个进程。检查器本身的 IO 驱动不会由证明导入。对照测试包括小阶、两个可达到的纪录矩阵和八个排除代表。`--controls` 与 `--layers` 自动比对对照输出，结果不作为证明输入。公理清单只出现 `propext`、`Classical.choice` 和 `Quot.sound`。

`--status` 让 Lean 在已编译的环境中直接比较定理类型，检查是否与所需的无前提命题按定义相等，并独立收集公理依赖。完整 `--replay` 也会执行这一步。两个区间命题是正对照。`--require-optimal` 要求 27 和 29 阶各至少有一个入口的类型正好为目标 `Exact.Optimal n D`，且公理属于上述三项。目前它按预期返回失败。检查的入口是 `Light.reduce27/29` 和 `Quotient.if_checked27/29`。脚本对环境的读取不会向任何 Lean 模块写入定理。

本机还保留了分批构建的缓存。从本机 Hadamard 工作区运行下面的 PowerShell 命令可以直接核对现有编译结果。压缩包不含这些缓存，独立复现请使用上面的完整命令。

```powershell
$here = (Get-Location).Path
$env:Path = "$here\..\..\.local\lean-4.36.0-windows\bin;" + $env:Path
$libs = Get-ChildItem -Directory ../../.local/verify/.lake/packages |
  ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }
$env:LEAN_PATH = "$here\.local\closure\post;$here\.local\closure\o;" + ($libs -join ';')
python -B Closure/check.py --existing --inputs --status
```

已证分支的回归测试可以单独运行。它们分别使用 `jobs27 0` 和 `jobs29 1`、`jobs29 2` 的空性证明，不涉及剩余分支。

```sh
lake env python -B ../Closure/check.py --decide-order 27 --pair 0 0
lake env python -B ../Closure/check.py --decide-order 29 --pair 1 2
```

下列是对仍未解决等式的实验，与上述验证分离。未给出 `--existing` 时会先编译全部模块。若复用现有产物，需先把对应输出目录加入 `LEAN_PATH` 再使用该选项。

```sh
lake env python -B ../Closure/check.py --decide-order 27 --remaining --pair 0 0
lake env python -B ../Closure/check.py --decide-order 29 --remaining
lake env python -B ../Closure/check.py --decide-order 27 --quotient --memory 2800
lake env python -B ../Closure/check.py --decide-order 29 --quotient --memory 2800
```

27 阶的索引依次为 `0 0`、`0 1`、`0 2`、`1 1`、`1 2`、`2 2`。仅给 `--decide-order` 会尝试整张 `need` 清单。仅加 `--pair I J` 使用中间编号 `Light.jobs`。用 `--quotient` 可以改用按层合并的清单，不能与上述两个分支选项合用。由于完整核内展开会消耗大量内存，实验脚本内置可调整的 `--memory` 和 `--heartbeats`。不要同时启动多组大任务。

## 本轮运行日志

第一次直接对两张 `need` 清单做内核归约时使用了当时的上界 264804945698 和 5058187894931。进程的 Lean 内存选项为 `-M3400`。27 阶在 337 秒、29 阶在 359 秒后分别报出 `(kernel) excessive memory consumption detected`。后续采用了更紧的上界和分支法。分支的失败或中断都不构成反例。

减少分支后，`jobs27 0`、`jobs29 1`、`jobs29 2` 的空性已由内核证明。其余分支上，部分自配对尝试因内存压力而提前中止。29 阶单独计算 `jobs29 0` 的一次尝试在约 252 秒时因系统可用内存低于 3.8 GB 被外部保护程序终止。尚未逐组核实所有分支。

逐层合并版本的内核实验先用 `-M1700`，27 阶和 29 阶分别在 11 秒、20 秒时耗尽指定内存。改用 `-M2800` 的首次检查在每阶约 141 秒时触发外部时限。随后取消时限，保留低内存保护，按阶数串行执行。外部监视器在系统可用内存低于 4.8 GB 时停止进程。27 阶在 207 秒、29 阶在 201 秒时分别触发保护，测得可用内存为 4.797 GB 和 4.620 GB。两次均未得到判定结果。交付的 `check.py` 仅设置 Lean 本身的内存和计算限额，未包含本机外部监视器。

下列摘录依次来自输入核对、三个批次的重放、定理签名、公理依赖和运行对照。三个批次涵盖互不相同的 30、1、1 个模块。运行对照中的 `witnessPassed=true` 是对已有构造的正对照。`rejectedAll=true` 表示没有一对通过必要条件。单独的 `decision27`、`decision29` 是以上两条已证分支回归命令产生的临时定理。

```text
Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
Source scan passed for 32 Lean modules
Greedy ordering sample 27 index 573 k 201090345984 words 12899450880000 class automorphisms 2 different arrays 6449725440000
Archive 27 rows 3868 above 3479 old verified 619 additional 2 distinct k 2
Exact Bareiss and raw matrix agreement [(1557, 201715163136), (1576, 201674852352)]
Greedy ordering sample 29 index 15000 k 4438989006816 words 2346549004800 class automorphisms 1 different arrays 2346549004800
Archive 29 rows 1062989 above 1062989 old verified 512 additional 6 distinct k 4
Exact Bareiss and raw matrix agreement [(866783, 4913656956355), (866823, 4941339530757), (866848, 4872133094752), (866851, 4844450520350), (866869, 4941339530757), (866871, 4844450520350)]
Kernel replay passed 30
Kernel replay passed 1
Kernel replay passed 1
Exact.Final.split27 : Split 27 198087192576 308234319090 removed27 Final.list27
Exact.Final.split29 : Split 29 4429211904320 5870798230210 removed29 Final.list29
Exact.Flat.global27 : Attained 27 13293406466724593664 ∧ Upper 27 (2 ^ 26 * 252500463604)
Exact.Flat.global29 : Attained 29 1188957517256767569920 ∧ Upper 29 (2 ^ 28 * 5046634155845)
Exact.Light.remaining27 : Exact.Replay 27 Exact.Final.need27 ↔ Exact.Blocks.Checked Exact.Light.rest27
Exact.Light.remaining29 : Exact.Replay 29 Exact.Final.need29 ↔ Exact.Tree.testPairs (Exact.Light.jobs29 0) = true
Exact.Light.reduce27 (h : Exact.Blocks.Checked Exact.Light.rest27) : Exact.Optimal 27 13293406466724593664
Exact.Light.reduce29 (h : Exact.Tree.testPairs (Exact.Light.jobs29 0) = true) : Exact.Optimal 29 1188957517256767569920
Exact.Quotient.split27 : Split 27 198087192576 308234319090 removed27 base27
Exact.Quotient.split29 : Split 29 4429211904320 5870798230210 removed29 base29
Exact.Quotient.if_checked27 (h : testPairs list27 = true) : Optimal 27 13293406466724593664
Exact.Quotient.if_checked29 (h : testPairs list29 = true) : Optimal 29 1188957517256767569920
'Exact.Final.split27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Final.split29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quadratic.batchReplay27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quadratic.batchReplay29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Flat.global27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Flat.global29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Panel.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Blocks.replay27_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Blocks.replay29_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Light.reduce27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Light.reduce29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.split27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.split29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.if_checked27' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.if_checked29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Direct.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.positive3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.positive5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Exact.Quotient.empty5' depends on axioms: [propext, Classical.choice, Quot.sound]
order=3 cut=0 count=1 rejectedAll=false
order=3 cut=1 count=0 rejectedAll=true
order=5 cut=2 count=1 rejectedAll=false
order=5 cut=3 count=0 rejectedAll=true
order=7 cut=9 count=0 rejectedAll=true
order=9 cut=56 count=0 rejectedAll=true
order=27 witnessPassed=true columns=49
order=29 witnessPassed=true columns=25
order=27 batch=2 rejectedAll=true
order=29 batch=6 rejectedAll=true
Module set and base source archive match
order=3 count=1 result=false
order=5 count=1 result=false
order=7 count=1 result=false
order=9 count=0 result=true
order=27 level=1 before=1 after=1
order=27 level=2 before=3 after=3
order=27 level=3 before=5 after=4
order=27 level=4 before=15 after=10
order=29 level=1 before=1 after=1
order=29 level=2 before=2 after=2
order=29 level=3 before=4 after=3
order=29 level=4 before=11 after=6
'decision27' depends on axioms: [propext, Classical.choice, Quot.sound]
'decision29' depends on axioms: [propext, Classical.choice, Quot.sound]
```

严格检查输出如下，退出码为 1。

```text
Exact.Flat.global27 boundsType=true standardAxioms=true
Exact.Flat.global29 boundsType=true standardAxioms=true
Exact.Light.reduce27 optimalType=false standardAxioms=true
Exact.Light.reduce29 optimalType=false standardAxioms=true
Exact.Quotient.if_checked27 optimalType=false standardAxioms=true
Exact.Quotient.if_checked29 optimalType=false standardAxioms=true
No unconditional Optimal theorem at the checked entry points for 27, 29
```
