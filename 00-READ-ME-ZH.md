# 27、29 阶符号矩阵最大行列式的 Lean 形式化

本版公开第二轮形式化结果，沿用原始命题和数值。令 $D(n)$ 为所有 $n$ 阶、每个元素均为 $1$ 或 $-1$ 的整数矩阵中绝对行列式的最大值。上游 [Exact.Optimal](supplements/MaxDetLean/Exact/Basics.lean) 同时要求给出达到者，并证明所有输入均不超过指定值。

## 结论及其边界

**29 阶原始全局最优性已在 Lean 中无条件闭合。** 结果为

$$
D(29)=1,188,957,517,256,767,569,920=2^{28}\cdot 320\cdot 7^{12}.
$$

[最终定理](research/Cover/Conclusion.lean) 的完整类型为

~~~lean
Upper29.Cover.Ends.Fast.optimal : Exact.Optimal 29 1188957517256767569920
~~~

[独立审计](research/audit/Order29.lean) 还直接用 29 阶整数矩阵、逐元素取值条件以及存在和全称量词检查同一命题。[实际输出](research/logs/round2/audit/order29.log) 中 `optimalType=true`、`standardAxioms=true`、`binders=0`、`bodyOptimal=true`。所依赖的公理是 `propext`、`Classical.choice`、`Quot.sound`。命题没有附加结构、归档覆盖或计算结果前提。

**27 阶最优性仍未闭合。** 目标是 $D(27)=13,293,406,466,724,593,664$。达到者已证，当前 Lean 无条件区间仍为

$$
198,087,192,576\le D(27)/2^{26}\le 203,133,168,717.
$$

## 29 阶从任意输入到有限证书

- 入口 [Cover/Conclusion.lean](research/Cover/Conclusion.lean) 调用的具体定理及证书沿 [逻辑说明](research/Cover/README.md) 查看。输入是任意 29 阶符号矩阵。假设有严格反例，先使每行和每列的元素乘积为正，再按移位 Gram 的秩选择行侧。两个操作均保持绝对行列式。
- [Global29](research/Global29/HANDOFF.md) 及 [Cover](research/Cover/README.md) 在原切点生成和验证可能的主块。主块每次取最大主子式，证明给出适用的扩张次序。最后只需覆盖一个 27 点主块及其两个余坐标。按位置恢复完成条件后，再排除能对应真实符号矩阵的情况。
- 主块层覆盖和两个末坐标的登记在 [Ascent](research/Cover/Ascent.lean) 与 [Decks](research/Cover/Decks.lean) 合并。有 5,849 项任务和 902,366 个初始地址。[Reports](research/Cover/Reports.lean) 证明合并后的剩余清单长度为零，[Live](research/Cover/Live.lean) 提供所需规则，[PoolCheck](research/Cover/PoolCheck.lean) 核对全部附加排除。若存在严格改进者，必须在这份空清单里出现相应任务，因而得到矛盾。达到者来自上游 `Exact.attained29`。
- 外部诊断在这条路线上曾给出不完整的证书，内核明确拒绝。补齐三个核心上的 5 个地址及 10 个平方事件后，相关计算和总定理均重新通过。见 [纠正与复现](research/Cover/README.md)。
- 第一轮 [Catalogue29](research/Catalogue29/Archive.lean) 的 1,062,989 个输入曾按移位 Gram 同列重数选择方向。本轮使用新的方向和覆盖，不能把第一轮的定向排除读成每一份 Gram 都不可实现。先前仅在较高切点成立的 [Upper29](research/Upper29/Result.lean) 亦未直接保证原始切点。

## 27 阶还要解决什么

- 只为排除**严格改进者**，从 [Rise.optimal](research/Global27/Ladder.lean) 的 `Tasks` 前提出发最直接。[Span](research/Global27/Span.lean) 证明两侧的每个最大八阶主块中，非对角值 3 的边组成匹配。每个这样的主块还足以检测全图中任意指定大小不超过 8 的独立集是否存在。
- 该路线得到 4 个主块标签、11 种首列、38 条有序剖面对。补上相对排列及交叉项后有 **184 个带标记的十阶模板**。每条模板还有 17 个坐标要完整覆盖和排除。184 不是剩余 27 阶矩阵的数量。
- 若要连同取等时两侧 Gram 的结构一并证明，可从 [Layout08](research/Global27/Layout08.lean) 的 276 个模板继续，或从 [Checkpoint](research/Global27/Checkpoint.lean) 的 890 个十一阶入口继续。后者的 `compute_optimal` 已将充分条件化为一次有限程序返回真。该布尔结论尚未证明。详细接口见 [Global27](research/Global27/README.md)。
- 第一轮 [Archive27.classify](research/Archive27/Main.lean) 已证明原档案 3,868 个编号输入中仅零基编号 2761 能实现。该分类可以在生成后应用。对所有原问题输入的覆盖仍需补上。
- [本轮外部整树计算](research/Global27/HANDOFF.md) 遍历了按批次计的 12,514,757 个 25 阶任务。3,945 个带标记终点中 3,864 个与档案行完全相同，其余 81 个有显式同步置换匹配。这些结果涉及档案全部 3,769 个置换类，支持继续沿原切点生成。尚未给出这项外部计算完备性的 Lean 证明。

## 审计覆盖范围

- 本轮新增 8,702 个 Lean 模块，第一轮 945 个模块的源码和编译对象哈希均未改变。合计 9,647 个本地模块经分批严格编译和统一导入。29 阶独立入口的本地导入范围是其中 8,335 个，计入入口本身。
- [不读取已导出公理摘要的独立检查](research/audit/Uncached29.lean) 从 29 阶最终声明出发，直接遍历内核环境中每个声明的类型和取值所引用的常量。共追溯 182,831 个声明，来自 8,272 个本地模块和 938 个外部模块。只见上述三条标准公理，且没有遇到第一轮的两个条件终点。可分别查看 [原始输出](research/logs/round2/audit/uncached29.log) 与 [分类统计](research/logs/round2/audit/uncached-stats.log)。
- [完整导入输出](research/logs/round2/audit/full.log) 中，Lean 进程退出码为 0。随后要求两个原始目标都无条件成立的脚本返回 1，列出的未闭合阶数只有 27。历史上两个名为 `optimal_if_empty` 的定理仍各有一个前提。29 阶新定理的完整类型已单独核对。
- [日志和对象复核](research/logs/round2/audit/check.log) 逐一对照最终源码、成功构建记录和编译对象，重点检查的 129 项公理报告与对象记录一致。未在本轮把全部 9,647 个模块从干净目录重编一遍，也未对全部模块进行额外内核重放。
- [22 个重点文件](research/logs/round2/audit/rebuild.log) 使用既有依赖重新编译，输出哈希逐一相同。[本轮额外内核重放](research/logs/round2/audit/additional.log) 去重后有 377 个模块全部通过，含这 22 个文件。加上第一轮 654 个，共有 [1,031 个不同模块](research/logs/round2/audit/replays.log) 留有与最终源码哈希吻合的额外重放记录。Global27 批次到时停止，仅计入实际通过者。

## 复核与接手

解压后进入 `maxdet-27-29`，先查 [本轮交接说明](research/HANDOFF.md)。以下两条命令只用 Python 3.11 及以上版本，分别验证源码与日志哈希、两轮编译和审计日志之间的一致性。它们不会重新运行 Lean。

~~~sh
python3 -B research/package.py
python3 -B research/audit/check_logs.py
~~~

另可运行下列命令直接检查 ZIP 中的文件、全部模块的源码哈希及两个达到者。脚本独立地从上游的二进制行编码构造矩阵，使用无分数整数消元复算行列式及 Gram 行列式。[输出](research/logs/round2/audit/exact-examples.log) 与两个达到者的数值吻合。这一步只检查实例，不能证明全局上界。

~~~sh
python3 -B research/audit/check_zip.py ../03-maxdet-27-29.zip
~~~

若要从源码编译，请准备 elan 和锁定依赖。使用 [矩阵工程的 Lean 4.36.0](supplements/MaxDetLean/lean-toolchain) 和 [锁定的 Mathlib](supplements/MaxDetLean/lake-manifest.json)。原仓库顶层另有历史工具链配置。下面两个选项独立可用，大型有限证书构建可能耗时很长。

~~~sh
bash research/verify29.sh
bash research/verify.sh
~~~

- [构建与重放说明](research/README.md) 给出工具链、分支构建、恢复方式和额外内核重放。源包不含编译缓存。
- [第二轮时间记录](research/ROUND2_STATUS.md) 保留过程中的计算失败、修改原因和对应重试。[变更](research/CHANGES.md) 说明原始输入和本轮新增内容的界线。[检索记录](research/literature/round2.md) 给出外部资料及检索局限。
- [第一轮概述](00-FIRST-ROUND-ZH.md) 和 [原始论文](paper/main.pdf) 都已保留。原仓库基线为 [a3f20f3](https://github.com/u5n/maxdet-27-29/tree/a3f20f3894d70b7e2d891f12c4db428635447a51)，本地核验由 [source-record](source-record/verify.py) 完成。未向 GitHub 写入。
