# 第二轮交接与复核说明

两阶目标均使用上游的 [Exact.Basics](../supplements/MaxDetLean/Exact/Basics.lean)。矩阵是 `Matrix (Fin n) (Fin n) ℤ`，每个元素取 1 或 −1。任选一阶，`Exact.Optimal n d` 同时要求存在一个绝对行列式为 d 的例子，以及每个这样的符号阵的绝对行列式均至多为 d。上游 `Exact.attained27`、`Exact.attained29` 保留。27 阶达界时两个 Gram 的分类还需要单独的声明。

## 两个原始命题的最终状态

**29 阶已无条件闭合**。请先核对 [最终定理原文](Cover/Conclusion.lean) 和 [独立验证的输出](logs/round2/audit/order29.log)。`Upper29.Cover.Ends.Fast.optimal` 的整个类型就是 `Exact.Optimal 29 1188957517256767569920`，没有额外前提。[声明依赖检查](audit/Uncached29.lean) 直接沿内核中实际类型和取值追溯，在 182,831 个声明中只见三条标准公理，未引用第一轮的两个条件终点。[统计汇总](logs/round2/audit/uncached-stats.log) 将实际追溯到的 8,272 个本地模块、另 938 个外部模块与总导入范围分开。

**27 阶仍有一个未闭合的生成计算前提**。严格改进者可从 184 条十阶带标记模板接续。若希望连取等时的 Gram 结构一并解决，可从 276 个模板或另一条路线的 890 个十一阶入口继续。单纯证明最优性无需先证明取等者的全部结构。[外部整树记录](Global27/HANDOFF.md) 的 3,945 个带标记结果全部与档案吻合，不能据此假设已在 Lean 中证明所有合法矩阵都被覆盖。

[总审计](logs/round2/audit/full.log) 中，Lean 检查本身返回 0。其后要求双阶均无条件的 Python 检查返回 1，缺少的阶数只有 27。统一导入所用的 9,647 个本地模块都已由 Lean 分批严格编译。第一次交付的 945 份源码及其当时使用的 945 个编译对象的哈希均保持不变。

## 先看审计的判据

[完整审计代码](audit/Full.lean) 和 [实际输出](logs/round2/audit/full.log) 同时保留第一轮两个条件定理和第二轮的两个指定目标。检查整个类型时，`optimalType=true`、`standardAxioms=true`、`binders=0` 和 `bodyOptimal=true` 必须同时出现。只看 `bodyOptimal=true` 会将有条件定理误读为已闭合。严格检查的命令行退出状态同时考虑两阶，有一阶未闭合就会返回 1。应先看 Lean 子进程的状态，再看最末行的两阶检查结果。

- [全模块图](logs/round2/audit/all-modules.log) 逐行列出源码哈希和直接依赖。需要进一步追踪某个声明时，从定义所在模块递归查表。完整图包含中途探索和初版实现，不能从“属于全图”推出“最终证明用到了这个辅助结果”。
- [局部导入统计](logs/round2/audit/subgraphs.log) 区分同一包内的不同验证范围。使用 `python3 -B research/audit/subgraphs.py --module Cover.Conclusion` 可以按依赖顺序得到 29 阶独立入口所需的全部本地模块名。统计包含入口本身，未计入外部工具链和 Mathlib，也不会自动排除虽已导入而未在最终证明项中使用的辅助模块。
- [第二轮逐模块索引](logs/round2/audit/build-index.log) 对应每个最终源版本的成功编译记录。[对象清单](logs/round2/audit/objects.log) 又从本次编译输出读取对象哈希、修改时间和导出常量的公理信息。仅有该清单不能代替内核检查。发生失败或内存耗尽时保留失败日志和后来的重试。判断最终状态应按索引查源码哈希。
- [离线日志检查](logs/round2/audit/check.log) 与 [第一轮记录复核](logs/round2/audit/first.log) 无须工具链。重新编译与额外重放请看 [README.md](README.md)。源包不含编译对象。没有预装工具链时需要自行安装锁定的版本，并让 Lake 能够取得依赖。
- 采用原工程 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。第一次检验 945 个模块时已另外重放其中 654 个。本轮构建分批进行，沿用原有未变源码的编译产物。一次编译本身包括内核检查。第二次独立重放使用 LeanChecker 对已提交给内核的常量再次验算。二者的次数分开记载。
- [本轮追加验证](logs/round2/audit/additional.log) 记录 377 个不同模块的额外内核重放，Cover 为 192 个、Global27 为 102 个、Global29 为 83 个。Global27 主批次的额外重放在 90/109 项返回成功后达到时间限制，其他重放批次中的 Global27 模块仍单独计入。连同第一轮共有 [1,031 个不同模块](logs/round2/audit/replays.log) 的额外重放。另有 [22 个重点文件](logs/round2/audit/rebuild.log) 在已有依赖上重新编译，编译对象哈希逐项吻合，且均已另外做内核重放。

## 27 阶的两个接续点

1. [Checkpoint](Global27/Checkpoint.lean) 的 `Global27.Checkpoint.compute_optimal` 需要 `Global27.Spacing.closeFrom 11 Global27.Packed.Pages.Level11 = true`。已核验的 11 阶层长度为 890，表示搜索的 11 阶入口。每个入口下的扩张代价可能迥异。若走这条路线，适合使用 `Packed.Solved` 版本拆成独立小证书。已有的部分实例可以参考 [Deep](Global27/Deep.lean)、[Alive](Global27/Alive.lean) 和 [PreflightExamples](Global27/PreflightExamples.lean)。
2. [PeakFilter](Global27/PeakFilter.lean) 至 [Layout08](Global27/Layout08.lean) 从每个体积最大的 8 点主块出发。[Panel08](Global27/Panel08.lean) 缩到 8 个标签，[Duo08](Global27/Duo08.lean) 进一步按单列扩张的行列式选前两列，保留 19 种首列和 61 个有序剖面。恢复相对重排以及内积后得到 276 个列表位置。已证 `Layout08.every` 覆盖这些最大主块上的实际放置。仍须证明 `Global27.Envelope.Checked 8 Global27.Envelope.Layout08.templates`，即在这些放置下的 27 阶候选全部落在已分类的档案中。剩下 17 个位置还需控制。若核验通过，可直接用 `Layout08.verify` 和 `Layout08.classify` 分别得到原始最优性和规范化后的取等结构。

两条路线给的是独立的充分条件，任选其一完成即可。890 与 276 是不同对象的计数，不能相减。对第二条路线，建议在每个模板内保持原来的最大主块约束与首两列的有序关系。先保留已验位次，再用全局上界、增广主子式的不等式和局部形式缩小后续列，最后把相对重排反映到真实坐标上。直接把每个 10 点模板当作无条件的最大 10 点主块会丢失合法候选。

[Clustered](Global27/Clustered.lean) 给出另一条交叉检验。若规范化后的 27 阶符号阵达到或超过目标，两侧 Gram 每一个最大 8 点主块都满足 `Order27.Clustered`。这个结论不能推到所有主块。原有的 [Archive27.classify](Archive27/Main.lean) 仍只需要在确认归档成员资格后调用，3868 个带编号输入中恰有零基 2761 可以实现。

### 严格改进者的进一步缩减

只要证明最优性，可以从第二条路线转入 [Strict](Global27/Strict.lean)、[Ladder](Global27/Ladder.lean) 和 [Span](Global27/Span.lean)。严格改进时最大 8 点主块体积至少为 261,257,803,334，3 边只能组成匹配，每一个这样的主块都能检测整个图是否存在指定大小的独立集，大小可取 0 至 8。行侧和列侧均成立。四个标签留下 11 种首列和 38 条有序剖面对，恢复交叉项和同时重排后共 184 条带标记模板。可从 `Global27.Envelope.Rise.optimal` 的 `Tasks` 前提出发检查这些模板的补全。这条路线不要求处理等于阈值的情形，也无法直接给出取等分类。

## 29 阶的逻辑接口

入口是 [Conclusion](Cover/Conclusion.lean)。[Chain](Cover/Chain.lean) 先对任意严格反例进行双边正规化及一次转置选择。这个方向由 [Global29](Global29/HANDOFF.md) 的秩判据决定。第一轮以重复列数选择方向的 1,062,989 行判据不能直接套用。新覆盖采用原始切点 `1188957517256767569920`，没有假定行列式除以 2²⁸ 后还能被 7¹² 整除。

- [Ascent](Cover/Ascent.lean) 将 26 点层的覆盖、后续 27 点扩张及保留筛合并到 `Ends.passed`。若严格反例存在，就有一个实现反例的最大 27 点主块及某个合法的末两行。
- [Decks](Cover/Decks.lean) 组合全部 27 点核心。具体的末两行必须在同一核心的登记表上出现。构建完成后，`deck_length` 及 `deck_weight` 分别给出待做双边检查的条目及其初始地址总数。每一个地址还可能有多个旧坐标重排。
- [Manifest](Cover/Manifest.lean) 接收已确认的排除及具体尚待验证的任务。[Reports](Cover/Reports.lean) 根据局部检查逐段合并，`Fast.remaining` 给剩余任务长度。只有在 `passed`、[额外的 836 条排除](Cover/PoolCheck.lean) 和 [实际短向量判据](Cover/Live.lean) 均有证明以后，才能用剩余任务的检查推出原始结论。
- [独立的 29 阶审计](audit/Order29.lean) 在原声明之外，直接使用整数矩阵、逐元素条件、存在量词和全称量词再次要求同一结论。详细构造、工作量记录与有限证书定位见 [Cover/README.md](Cover/README.md)。

## 历史与资料

- [第一轮交接](FIRST_HANDOFF.md) 和 [第一轮概述](../00-FIRST-ROUND-ZH.md) 保留当时的结论和方法。第一轮模块的状态与第二轮无条件目标要按各自的时间和切点读。
- [第二轮时间记录](ROUND2_STATUS.md)、[变更一览](CHANGES.md) 与 [检索记录](literature/round2.md) 分别给出本轮过程、归档边界和来源局限。
- 原论文及原始补充包均保留。全部新结果在本地完成，没有发布到远端。
