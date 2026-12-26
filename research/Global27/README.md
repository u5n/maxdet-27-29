# 27 阶原阈值覆盖

本目录对应原始结论 `Exact.Optimal 27 13293406466724593664`。**此结论还没有在 Lean 中无条件闭合。** 已经给出在原阈值上完备的有限生成算法、可分支验证的证书接口、经过内核计算的若干整层和末端实例，以及任意高行列式候选的结构限制。仍需验证生成树的剩余分支。以下各项分别标明其量词范围。

交接记录、已验范围及实际时间见 [HANDOFF.md](HANDOFF.md)。

## 可直接阅读的入口

| 文件 | 已经证明的内容 |
| --- | --- |
| [MAXIMA.md](MAXIMA.md) 与 [Span.lean](Span.lean) | 只对严格改进者，任意最大八阶主块是至多三条边的匹配及孤立点。对每个不超过 8 的大小，主块内有该大小的独立集当且仅当全体有该大小的独立集。 |
| [Ladder.lean](Ladder.lean) | 对原始最优性要排除的严格改进者，完整检查了 4 个八阶标签、11 条首列、38 条前两列记录的覆盖，并由 [Span.lean](Span.lean) 核验恢复后共有 184 条带标记的十阶模板记录。尚待检查后续 17 个位置。 |
| [Complete.lean](Complete.lean) | 任意符合 `Exact.Candidate` 且归一化行列式参数至少为 198087192576 的矩阵，都在有限生成式 `leaves` 的同步置换闭包中。正规化符号矩阵在行、列两侧分别适用。 |
| [Harvest.lean](Harvest.lean) | 在 25 阶先滤主列、再滤副列、恢复换位类内位置的生成式 `harvest (layer 25)` 保持完备。 |
| [WIDTH.md](WIDTH.md) | 对规范 Gram，以所有非 −1 的非对角条目连边。严格改进者的两个图都有 5 到 14 个点的最大独立集。上限 14 包含取等以及异常边。 |
| [Checkpoint.lean](Checkpoint.lean) | 在经过验证的 11 阶层，每个最大主子式及每条可完成的合法路径都满足相应的标签覆盖。 |
| [Panel08.lean](Panel08.lean) 和 [Clustered.lean](Clustered.lean) | 任意 8 阶最大主子式的标签从 109 个筛至 8 个，主块上值 3 的边形成不交团，余下非对角值全为 −1。该结论包含取等，行列两侧均适用。 |
| [Duo08.lean](Duo08.lean) 和 [Layout08.lean](Layout08.lean) | 在该主块上按单列扩展行列式排序，第一列有 19 条记录，前两列有 61 条有序记录。恢复相对位置和交叉条目后覆盖 276 条十阶模板记录，余下 17 个坐标还要验证。 |
| [Deep.lean](Deep.lean) | 从实际 24 阶主块出发的一个完整分支，包含一步生成、两个 25 阶任务和末端检查。命题是 `Solved 24 LabelRoot`，其定义只处理带该标签且可以继续到合法末端的路径。 |
| [PreflightExamples.lean](PreflightExamples.lean) | 另有两个 25 阶主块分别在素位 11 和 2 上，无须枚举扩展列就能排除。 |
| [ENVELOPE.md](ENVELOPE.md) | 在任意已知主块上用 Schur 补、秩一修正和有理数乘积界控制全部补全。由此给出按最大主块向前生成的另一条完备性证明。 |
| [PeakFilter.lean](PeakFilter.lean) | 一般上界、最大主块的两种排除证书、任意外部列与列对的条件、第一和第二外点的有序覆盖、同步恢复相对位置及完整 \(r+2\) 阶模板。 |
| [METHOD.md](METHOD.md) | 搜索规则、局部形式、格点筛和逐层证书的数学说明。 |

前两行的生成式都是确定的 Lean 函数。完备性定理无须假定上游文件已经覆盖任意候选。要从生成式推出最终结论，还需要证明所有保留下来的 27 阶结果都能逐项归到已由 [Archive27](../Archive27/README.md) 判定的 3868 行中，或者在更早的分支上证明不可能出现真正的符号矩阵。外部程序可以提供待验证的标签、置换和数值证书。

## 原问题还差什么

以下名字都在 `Global27` 名空间中。若优先原始最优性，首先看 `Envelope.Rise.optimal`。它的前提 `Envelope.Rise.Tasks` 明确要求覆盖上述 184 条模板的全部合法补全。这里的量词只涉及严格改进者的最大八阶主块，不能由此推出取等结构。

[Checkpoint.lean](Checkpoint.lean) 给出另两种充分条件。

* `Checkpoint.compute_optimal` 的前提是 `Spacing.closeFrom 11 Packed.Pages.Level11 = true`。这是对有限程序最终一次布尔运算结果的要求。
* `Checkpoint.verify_optimal` 的前提是 `Packed.Solved 11 Packed.Pages.Level11`。它可以沿树分解成多个 `Transfer`、`Solved` 或 `Closed` 证书。完全不依赖历史归档覆盖假设的结构性剪枝也可以在这里接入。

两条定理的结论都是原始 `Exact.Optimal`。相应的 `compute_rigidity` 和 `verify_rigidity` 还保留同一前提，并在正规化且达到原阈值时，给出绝对行列式以及两侧 Gram 同时为标准型的结论。后者只分类到 Gram 层次。全部类型和公理见 [logs/axioms.log](logs/axioms.log)。

另一个可独立推进的入口是 `Envelope.Layout08.verify`。它的前提是 `Envelope.Checked 8 Envelope.Layout08.templates`。这个前提只涉及每个最大 8 阶主块和两个最高单列扩展，允许并列。它要求覆盖这 276 个带标记模板的全部合法补全，并不假设它们会继续遵守 11 阶检查点的反向贪心路径。满足相同前提时 `Envelope.Layout08.classify` 给出阈值以上的正规化行列 Gram 结构。用 `Envelope.Duo08.verify` 时，可以直接从 61 个有序剖面记录的 `Decided` 前提入手。

## 已核验层与计算量

从空矩阵起，经由 [Levels07.lean](Levels07.lean) 至 [Levels11.lean](Levels11.lean) 的各层标签数量依次为 1、1、3、4、10、14、29、50、109、217、431、890。标签使用原始六位有符号偏移编码。标签个数只反映这次证书的覆盖范围，不声称是同构类数，也不保证其中每个标签都能继续或实现。11 阶的数量由 `Checkpoint.count` 单独核验。证书生成阶段没有调用符号矩阵分类结果来假设任意未检查分支为空。

[Part12_000.lean](Part12_000.lean) 和 [Part12_001.lean](Part12_001.lean) 验过了从 11 到 12 阶的前 96 个父标签，未形成完整的 12 阶层。[Alive.lean](Alive.lean) 给出逐层传递死分支的规则。若已证某批标签无法跨过下一步，可在最大主块上用 `Packed.maximum_prune` 立即剔除，也可在可完成路径上沿 `Packed.Dead.jump` 递归向上剔除。

[repro/edges.data.gz](repro/edges.data.gz) 保存至 14 阶的外部生成提示。外部搜索在第 12、13、14 层分别报告 1996、4502、10217 个标签。是否在内核里闭合某一整层，只看对应 `Frontier` 定理及其严格编译记录。跨越最后两列的负担尤大。最终一层的局部排除、两列的格点条件和分支合并在 [Branches.lean](Branches.lean)、[Prune.lean](Prune.lean)、[Sieve.lean](Sieve.lean) 和 [Tickets.lean](Tickets.lean) 中分别提供。

## 复核

依赖整个研究项目锁定的 Lean 4.36.0 和 Mathlib。依赖项目中的 `Exact`、`Archive27`、`Order27` 和 `Cover.Maximum`，需要先把它们的已编译模块置于 `LEAN_PATH`。在项目的 `research` 目录内可以执行下列命令。

```sh
python3 -B Global27/repro/verify.py
python3 -B Global27/repro/verify.py --hints
python3 -B Global27/repro/verify.py --profiles
python3 -B Global27/repro/verify.py --cross
python3 -B Global27/repro/verify.py --edges --sample
python3 -B Global27/repro/verify.py --audit
python3 -B Global27/repro/verify.py --compile --audit
python3 -B Global27/repro/width.py
python3 -B Global27/repro/cross.py
python3 -B Global27/repro/check_pivots.py
```

默认命令核对每个最终版本的源文件哈希，检查禁止的证明捷径并检查模块内部依赖。`--hints` 从已保存的标签提示重建生成的 Lean 模块并逐个比较哈希。`--profiles` 还会复核 [ENVELOPE.md](ENVELOPE.md) 的外部试算。`--edges` 从上游代码重新生成提示，`--sample` 在同一批 25 阶主块上比较两种外部配对实现。后两项需要支持 C++20、OpenMP 的 g++ 和 GMP。普通 Python 命令只用标准库。请启用 Python 的断言检查。

`--audit` 统一导入本目录的所有模块，打印 [logs/targets.txt](logs/targets.txt) 中每个声明的类型和公理，再检查公理名单。`--compile` 在新临时目录内按拓扑次序以单线程、同步、警告作错误的方式重建所有本目录模块，可能耗时很长。全项目编译入口见 [上级说明](../README.md)。[logs/build.log](logs/build.log) 按 UTC 时间记录每次成功构建所使用的源码哈希。[logs/modules.sha256](logs/modules.sha256) 为最终源码清单。[logs/outputs.tsv](logs/outputs.tsv) 另给出本次构建环境中的 .olean 文件哈希，供核对编译产物。[logs/failed.log](logs/failed.log) 是开发阶段失败的尝试，包括更早版本或依赖尚未产出的尝试，不应与最终模块的审计结果混淆。

## 外部证据和未采用的路径

**外部整树运行已完成。** 从 UTC 05:13:07 至 10:25:08，[按原始阈值的外部程序](repro/faithful.py) 在末端累计处理了 12514757 个按批次计的 25 阶任务，得到 3945 个不同的带标记终端矩阵。重跑过程中每批内部去重，未全局消除较早层次中跨批次的重复。[逐项核对](logs/cross.log) 于 UTC 10:25:17 通过，其中 3864 个直接等于历史归档中的行，另 81 个通过完整同步行列置换匹配。结果覆盖了历史档案的全部 3769 个置换类。原始输出、置换记录和复现说明见 [HANDOFF.md](HANDOFF.md)。这一步没有在 Lean 中对外部程序进行验证，也没有证明全部 184 条模板的后续补全已受控。

[repro/faithful.py](repro/faithful.py) 和 [repro/lattice.py](repro/lattice.py) 都只生成外部比较工具。前者直接适配上游 `tree.cpp` 及 `minor.hpp`，后者再加入格点筛和额外的上限检查。生成前后的内容摘要保存在日志中。C++ 的有界整数、图重排和执行行为没有当作 Lean 的计算规则使用。

[logs/comparison.log](logs/comparison.log) 中两种程序在选取的 94 份 25 阶主块上，得到逐字节相同的 1353 条末端输出。样本包括重复输出，分母是终端配对工作量。第二种实现在 1485206 对上尝试格点检查，提前筛掉 318264 对。额外上限在该样本上没有提前拒绝。样本选择见 [repro/comparison.py](repro/comparison.py)。[logs/raw-partial.log](logs/raw-partial.log) 是取消局部过滤的早期试跑，人工中止。[logs/lattice-pinned-partial.log](logs/lattice-pinned-partial.log) 及 [logs/lattice-partial.log](logs/lattice-partial.log) 是两次提前停止的备用试跑。上述日志都不支持全局完备性结论。

单独运行 [repro/cross.py](repro/cross.py) 使用精确整数和 15 个局部检验复核上游归档。它把 3868 个标签分成 3769 个同步置换类。着色仅作初筛，每个接受的匹配均核验全部矩阵条目。这个数值来自外部复核。Lean 对归档全部行的判定仍使用原来 3868 个带编号的条目。



[logs/archive.log](logs/archive.log) 记录的是先前使用整数三角合同变换复核全部归档的结果。最终的 [repro/cross.py](repro/cross.py) 默认改用对称无分数消元。若前导主子式为 \(D_i\)，则主元 \(D_i/D_{i-1}\) 和整数 \(D_i D_{i-1}\) 有相同的平方类。加 `--full-pivots` 可以逐个和三角合同变换的主元相互核对。[logs/pivots.log](logs/pivots.log) 是固定间距的 40 个样本上用两种表示验过的 1080 个平方类。这里所有算术复核都是独立于内核的外部检查。
