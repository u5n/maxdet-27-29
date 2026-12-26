# Global27 接手记录

本轮 UTC 2026-12-26 约 04:08 开始 27 阶分支。此目录保留针对全局阈值的生成、过滤、标签覆盖、末端检查及结构证明。第一条成功编译记录为 04:37:10，最后一次修改后的 `Span.lean` 于 10:06:53 实编成功。10:13:51 统一导入全部 112 个最终模块，核对源哈希，打印并审计 [104 条声明](logs/axioms.log)。使用 Lean 4.36.0，严格编译采用 `-j1 -DElab.async=false -DwarningAsError=true`。审计中公理仅出现 `propext`、`Classical.choice`、`Quot.sound`。文件哈希见 [modules.sha256](logs/modules.sha256) 及 [outputs.tsv](logs/outputs.tsv)。这轮核对没有再次从头重建全部模块。

本目录除清单自身外的全部文件哈希见 [logs/inputs.sha256](logs/inputs.sha256)。可在 `research` 目录运行 `sha256sum --check Global27/logs/inputs.sha256`。

## 原始结论与未证前提

`Exact.Optimal 27 13293406466724593664` 仍未无条件证明。旧入口 [Order27.optimal_if_empty](../Order27/Residual.lean) 保持原样。目标中的数值未改变，所有数值均在整数及有理数上验证。

1. **优先原始最优性**。看 [MAXIMA.md](MAXIMA.md) 和 [Ladder.lean](Ladder.lean)。`Global27.Envelope.Rise.optimal` 的明确前提是 `Global27.Envelope.Rise.Tasks`。证明任务为对任意严格改进候选及任意最高八阶主块，若前十个位置按 `Roots` 的约束放在模板列表中，就要给出 `Archive27.Listed Archive27.archive G`。也可证明该类候选不可能存在。严格改进者的八阶主块满足 4 个标签、11 条首列、38 条有序剖面对、184 条带区分指标的十阶模板覆盖。所有其余 17 个位置的合法补全尚未排除。可用 [Span.lean](Span.lean) 的 `Rise.captures` 将整个图的独立集约束传递给这批任务。
2. **同时处理取等**。见 [ENVELOPE.md](ENVELOPE.md) 和 [Layout08.lean](Layout08.lean)。若包含等号，换用八个标签及 276 条模板，并保留 `Checked` 作为前提。严格改进者的四个标签不适用于原取等者。`Layout08.classify` 在相同前提下分类到两个 Gram 的同步置换轨道。
3. **直接沿已实编搜索树继续**。看 [Checkpoint.lean](Checkpoint.lean) 及 [METHOD.md](METHOD.md)。到 11 阶的 890 个标签已有整层覆盖。第 12 阶目前只核实从 96 个父标签出发的转移；不能假设未做分片已经通过。沿反向删除贪心树核验时，未必每个访问到的 8 阶或 11 阶主块都是全局同阶最大的主块。因此不可直接以较小的最大主块表替换逐层搜索表。这条路径更适合复用已有的 `Packed.Solved` 和 `Packed.Transfer`。
4. **末端**。完整的归档内判定仍由 [Archive27](../Archive27/README.md) 提供。新增 `Global27` 的局部平方类检查、格点筛和配额恢复用于降低生成阶段的工作量。外部程序的搜索日志及其与档案的比对不能代替 Lean 内核的剩余覆盖。

## 可重放部分

复现命令见 [README.md](README.md)。`repro/verify.py --audit` 输出完整声明类型及公理。`--hints` 重建随包的生成模块，`--profiles` 还检查主要规模试算。`--edges` 从未修改的上游树程序重新产生各层输入。一般上界和模板证明都不读取外部程序的运行日志。Mathlib 依赖冷加载期间的内存及 I/O 可能明显增加，建议控制并行。

[logs/profiles.log](logs/profiles.log) 记录 UTC 10:19:19 完成的外部重建。21 个由程序产生的 Lean 文件全部和本次内核检查的源码相同。七、八阶最大主块筛选、有序对和阶间下界的具体证书都在重建清单中；一般定理及证明程序本身是手写 Lean。[logs/resources.log](logs/resources.log) 是后段模块开发时收集的编译耗时和抽样峰值内存，包含已修正的失败尝试。该日志不代表整轮总用时。

## 独立外部计算

外部程序从空的前缀开始，在原始阈值上完整跑完了一次，见 [logs/faithful.log](logs/faithful.log)。[logs/cross.log](logs/cross.log) 对所得的 3945 个不同终端标签逐项核验。3864 个与归档行逐字相同，另 81 个以同时置换行列的方式匹配到归档。归档本身有 3868 个标签，分属 3769 个置换类。这次外部输出命中了全部 3769 类，未出现归档外的标签类。单个类可以在不同标记顺序下重复出现。

[repro/faithful.txt.gz](repro/faithful.txt.gz) 是原始外部终端输出，[repro/map.txt.gz](repro/map.txt.gz) 是对应关系，编号从零开始。可用 `python3 -B Global27/repro/verify.py --cross` 重放独立比较，或用 `--full` 重新生成 C++ 程序、运行整个搜索并核对归档。后一项可能耗费数小时。对实际终端矩阵所作的整数与置换检查，无法证明外部 C++ 程序没有漏项。这个计算没有被当作 `Rise.Tasks` 或 `Checkpoint.verify_optimal` 的 Lean 证明。

本目录于 2026-12-26T10:25:37+00:00 冻结。
