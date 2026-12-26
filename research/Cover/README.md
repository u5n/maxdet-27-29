# 29 阶原始切点的生成与验算

本轮结论 `Upper29.Cover.Ends.Fast.optimal : Exact.Optimal 29 1188957517256767569920` 已于 2026-12-26 10:31:48 UTC 通过严格编译。[独立的原命题审计](../logs/round2/audit/order29.log) 和 [不读取导出公理摘要的依赖遍历](../logs/round2/audit/uncached-stats.log) 均通过。高于原切点的输入已从存在性归约到空的待办清单，证明中无外部覆盖假设。

本目录按主块大小分层。所有索引从 0 开始。字母编号通常标识文件或任务，不能混用。尤其是 27 点核心编号与第一轮 29 阶归档的行号无关。

## 原命题

设 X 是任意 29 阶正负一矩阵，G = XXᵀ。原切点 c = 1188957517256767569920，亦即 2²⁸ · 320 · 7¹²。在整数上直接比较 |det X| 与 c。严格反例满足 det G > c²。取等例用第一轮已有的 Exact.attained29。整个论证都不需要把 |det X| 写成 2²⁸ · m · 7¹² 并令 m 为整数。

全程使用 Lean 4.36.0 与原 Mathlib 锁。正式重建运行上级 [README.md](../README.md) 中的 research/check.py。手工浏览时先读 [Chain](Chain.lean)、[Manifest](Manifest.lean) 和 [Conclusion](Conclusion.lean)，再按需要展开。自动生成的源文件已随包交付，核验者不必重新搜索证书。

## 三个主要步骤

1. **选方向与主块。** 归一化后 X 与 Xᵀ 至少有一侧满足 [Global29.Fits](../Global29/Orient.lean)，从而同时约束所有主块的位移秩。这个选择与 Catalogue29.Smaller 不同，在本分支中不能直接引用第一轮按 Smaller 排除的总定理。对所选一侧，取体积最大的 27 点主块 R，在 R 中再取最大的 26 点主块。[Maximum](Maximum.lean) 用 Jacobi 恒等式和 Schur 比率单调性证明最大主块可沿允许的步骤到达。[Nest](Nest.lean) 记录最后两行如何与这个主块相接。这一步不要求所有矩阵在每一层共享同一条贪心路径。
2. **覆盖核心。** [Encoding](Encoding.lean) 及 [Change](Change.lean) 从候选 Gram 矩阵导出整数编码，反过来验证重标号。对 28I + J 的偏差除以 4 后使用十六进位编码。每个有限层只需覆盖实际候选，允许同构重复，也允许多余记录。先通过 [Lift25](Lift25.lean)、[Lift26](Lift26.lean) 到达长度 2,767 和 26,112 的层。由 [Global29.Reduce26](../Global29/Reduce26.lean) 及取向只须继续 1,540 项。[Drive](Drive.lean)、[Axis](Axis.lean) 验证逐项扩展及重标号，目标层长 36,889。[Filter](Filter.lean)、[Retain27](Retain27.lean) 再用秩限制，剩 8,084 项。[Ascent](Ascent.lean) 把这几段接回任意原始反例。
3. **检查两条边界。** 对每个不能预先排除的 R，先收录两边都有可能用到的 28 点地址。[Chart](Chart.lean) 允许较强侧与较弱侧对应同一张表，但两者各有自己的旧坐标重排。再按 [Relative](Relative.lean)、[Assemble](Assemble.lean)、[Finish](Finish.lean) 恢复相对次序、最后一个内积和真实行列式。只要实际矩阵还可能存在，必须有一条回调命中它。最终排除的是全部可能回调。经检查的布尔算法即便保留额外候选也不会影响排除的可靠性。

## 两条边界的具体核验

- [Deck](Deck.lean) 记录每个核心的穷尽路线。特殊 27 行不可能性证明、空注册或已证明无可用地址对的条目可以直接关闭。其余共有 5,849 项任务和 902,366 个注册地址。注册一项不表示该地址能由符号矩阵实现。
- [Transition](Transition.lean)、[Trim](Trim.lean)、[Branch](../Global29/Branch.lean) 及后续模块使用子式、秩和乘积界，先检查从注册到保留地址的删减。另有局部独立证明，例如 [Star](Star.lean) 对删一点出现 26 点固定面板的核心应用已证定理。[Live](Live.lean) 从 [Global29.Short](../Global29/Short.lean) 导出 28 行的短奇向量阻碍。
- [Fan](Fan.lean)、[Rays](Rays.lean)、[Coarse](Coarse.lean) 检查最后二次式和可能的完全平方，包括端点及并列。筛的掩码只用于加速，每一处跳过均有明确的必要性判据。保留下来的平方位置仍需逐项恢复并证明排除。
- [OddLift](OddLift.lean) 是短向量排除的一般证明。除去 2²⁸ 后的行列式 k 与特定的标签关联时，必须同时核对行列式及重排。另有 836 条不需要这种标签的记录，经 [FreeTheory](FreeTheory.lean)、[PoolCheck](PoolCheck.lean) 逐格核对。原归档只提供所需证据的线索。[Odd/All](Odd/All.lean) 及终端登记中的每一项仍需以当前方向下可用的定理证明。
- [Manifest](Manifest.lean) 让一个空的剩余清单具有精确含义。若存在严格改进者，则归一化并选择方向后，必须在剩余任务中找出见证。合并两页时证明清单长度和地址对总数相加，无需展开成一个巨型列表。Report.done 和 Report.complete 均要求已证明的排除，Report.pending 保留尚需检查的输入。这一接口在计算未完成时也能明确表示剩余义务。

## 如何追踪证书与生成器

以下脚本用于发现、压缩或排程。执行会改写生成的源码或工作目录。建议在独立副本中使用。Lean 不依赖 Python、C++ 的推断正确，也不读取运行期网络资源。

| 任务 | 相关文件 |
|---|---|
| 前缀与层表 | prefix.py、emit.py、join.py、Frames*.lean、Steps、Segment*.lean、Bank*.lean |
| 26→27 的编码、查表和重排 | profile.py、tables.py、bridge.py、axis.py、filter.py、Tables、Routes、Flows、Filters |
| 收录 28 点单边界 | terminal.py、sieve.py、harvest.py、sheets.py、partition.py、Sheets、Pairs |
| 搜索终端证据 | diagnostics 下的脚本与压缩记录，odds.py、pool.py、trim.py、mapreceipts.py、prune.py |
| 实际任务 | deck.py、packets.py、proofs.py、tailgen.py、subdivide.py、report.py、cluster.py |
| 等价的内核递归版本 | rush.py 后接 express.py，rapid.py 后接 swift.py 及 fragment.py，direct.py，cruise.py |
| 编译辅助工具 | build.py、stream.py、worker.py、fleet.py，仅用于已有依赖时的分批编译 |

生成工具的输出不作为证明。加速版本保留旧判据，使用等式定理连接新的 Nat.rec 和 List.rec 计算与旧算法。对应的 TSV 文件可追溯采用哪个版本。不同分组下 Lean 模块名可能不同。分片使用的数据、证书和定理均在实际 .lean 文件内。按 research/check.py 产生的完整依赖图重建可避免依赖临时进程和对象时间戳。

focus.tsv 记录按 Fits 选方向后所需的表与当时已核验的附加表。optional 内 .lean.gz 均不在项目编译图中，也不计作已核验的 Lean 模块。仅为继续探索另一个选方向的方案，可在独立副本运行 python3 -B research/Cover/focus.py --restore。恢复后先按需核验，再用 --separate 还原交付时的编译范围。原有方向及可选方向使用的层号和行号并不完全相同。

请以 [第二轮过程记录](../ROUND2_STATUS.md)、[构建与核验记录](../logs/round2) 及 [严格类型审计](../logs/round2/audit/full.log) 判断本包的完成状态。未列入正式 Lean 声明的外部统计，包括单个 C++ 运行报告中的节点数，均不作定理使用。

## 长等差数列与终端分片

粗筛每条等差数列只前进 16 步。如果在此之后仍不能确定越界，当前输入会失败。第一次对 6255 号验证时，Lean 明确拒绝了第 0 行的粗筛提案。重新检查 [原始区间](diagnostics/progressions.py) 找到 13 个额外位置，分布在 6255、6680、6687、6730 和 6855 号核心中。检查的整数条件为

$$
49(ef-c^2D) > (64D+\min(x,4D-x))^2,
$$

其中 D 是 27 点主块的行列式，e、f 是两个 28 点扩张的行列式，x 是起始余数。单位步长为 4D。这里记录的数字是排程诊断，最终判断由 Lean 作出。

[Widen](Widen) 保持原来的核心、地址、区间及其顺序，将这些额外位置移至完整的相对重排检验，给每个新位置附一个空的候选清单。只要有一个需要处理的平方见证，空清单就会被拒绝。每项 Widen 定理证明原来的首部证书仍然适用。该做法不要求在 Lean 外部信任任何平方筛或数值近似。

最后一组确定性源码调整按以下顺序执行。执行前须用生成器准备完原始各页、完成 cruise.py 及 cluster.py，且未应用下列调整。随包的 Lean 源码已经应用，无须重复。

~~~sh
python3 -B research/Cover/spread.py --key 6255 --count 1
python3 -B research/Cover/spread.py --key 6680 --count 2
python3 -B research/Cover/spread.py --key 6670 --count 4
python3 -B research/Cover/widen.py
python3 -B research/Cover/distribute.py
python3 -B research/Cover/diagnostics/progressions.py
python3 -B research/Cover/bind_reports.py
python3 -B research/Cover/restore_offsets.py
~~~

spread.py 按连续段切分三份计算量较大的终端命题。distribute.py 再把最初的长段拆成独立模块，以减少同一进程里驻留的中间项。两种分片脚本均断言全部声明得以保留。widen.py 同时更改有关终端命题、汇总页和额外证书。分片编号以局部段号为准，不表示删掉了任何地址。

## 共享加载的扩张页

[轴生成器](axis.py) 最初按每页至多 72 个前缀的单位生成 22 个证明文件。首 7 页已经通过后，[fuse.py](fuse.py) 将其余 15 份尚未检验的文件合并为 [F007_021](Flows/F007_021.lean)，以便它们在同一进程里共享依赖。它保持每页的命名空间、局部选项、定理声明及证明正文，并只调整导入。合并前的版本在 optional/before-fuse 内，另有 [合并核对日志](../logs/round2/fuse.log)。重新生成全部扩张页时应在 axis.py 后运行 fuse.py。其余生成器的 TSV 哈希均对应完成该生成步骤时的输入和输出，最终源码哈希以全模块图及交付清单为准。

同样为了减少依赖的反复加载，[bind_reports.py](bind_reports.py) 在生成普通报告并应用 [widen.py](widen.py) 后合并第 1–6、7–10、11–12 和 19–21 号报告。15 份正文和原顺序保持不变，先前的 15 份文件和汇总文件可用 `--restore` 从 [optional/before-bind-reports](optional/before-bind-reports/) 恢复。合并前后的 SHA256 见 [bind-reports.log](../logs/round2/bind-reports.log)。归档提供合并后的完整源码，常规复核直接编译即可。

## 如何核对整数分界的修正

这里说明用于**提出候选位置**的外部程序为何要改。设整数参数为 $h$，二次式为

$$
Q(h)=N-(14z+Dh)h, \qquad D>0.
$$

实数顶点位于 $a=-7z/D$。从 $c=\lceil a\rceil$ 起向右、从 $c-1$ 起向左，各自越走越低。这样才可以在每一侧首次不超过阈值时停止。[早期诊断程序](diagnostics/original-final.cpp) 用了 C++ 向零截断的整数除法。在 $a$ 为正非整数时，右侧会从顶点左边开始。如果第一点未超过阈值、第二点却超过，旧程序会漏掉后一项。Lean 的内核计算在 6161、6654 和 6694 号出现具体拒绝，原判断不能通过。

[修正后的程序](diagnostics/final.cpp) 在商与分母之积小于分子时将商加一。这是独立诊断中使用的分界。重跑时从所有 [Packets](Packets) 读取已经登记的具体字和行列式，配合 [27 阶层表](diagnostics/gen) 核对 4,827 个非空输入。对另外一类输入，首部判据已将全部地址排尽。以下均为外部工作量记录。

| 诊断量 | 原始提案 | 修正后 |
|---|---:|---:|
| 计入并列的有序地址对 | 6,789,709 | 6,789,709 |
| 粗筛标记的位置 | 49,128 | 49,133 |
| 恢复重排后的平方事件 | 45,178 | 45,188 |

另有前文的 13 个长等差数列位置，它们需要执行额外检查，未计入这里按粗筛平方事件选出的 49,133 个位置。

[五个新增位置](diagnostics/additional-mask.txt) 产生 [十个额外事件](diagnostics/additional-end.txt)，每一事件均有 [具体证书](diagnostics/additional-resolutions.txt)。其中 7 项使用秩排除，3 项明确给出到短向量标签的重排。[restore_offsets.py](restore_offsets.py) 生成三个补充输入，保留已核对的地址和区间，增加需完整检查的位置及证书。每个补充输入都另证原来的首部检查继续有效。源文件分别为 [T6158](Tails/T6158.lean)、[T6654](Tails/T6654.lean)、[T6694](Tails/T6694.lean)，其中 T6158 内含第 6161 号。两处调用位于 [B016](Reports/B016.lean)、[B017](Reports/B017.lean)。五份输入的旧版均在 [before-offsets](optional/before-offsets/) 中，可在副本中运行 `restore_offsets.py --restore` 还原。

如需单独复查 C++ 修正，在项目根目录执行以下命令。需要 Python、支持 C++20 和 OpenMP 的 g++ 及 GMP 开发头文件。脚本临时编译诊断程序、重新生成每个额外位置及其见证，再逐字节对照修改过的五份 Lean 源码。[实际运行](../logs/round2/verify_offsets.log) 完成所有比较。编译器对从另一个文件引入而未调用的辅助入口有一条警告。

~~~sh
python3 -B research/Cover/diagnostics/verify_offsets.py
~~~

这些计算仅解释如何得到有效输入。Lean 复核不需要运行 C++；它在任意高值候选上证明穷尽性，所有跳过的位置均有必要条件支持。合并末端报告时，[Manifest](Manifest.lean) 要求任何可行的遗漏反例都属于剩余清单。[Reports](Reports.lean) 计算出这份清单的长度为零。[Conclusion](Conclusion.lean) 在使用已经证明的规则和排除证据后，给出原始整数行列式的无条件全局最优性。
