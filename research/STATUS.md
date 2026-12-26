# 本轮进度与证据边界

工作时间起点为 2026-12-25 17:58:36 UTC，主控自 17:59:13 UTC 起有明确工具日志。目标截止 2026-12-26 00:58:36 UTC。本文件随里程碑更新。

## 基线与复核

- GitHub main 为 `a3f20f3894d70b7e2d891f12c4db428635447a51`，tree 为 `3f5ca22c5a0a57d9c80564fecaa67a272d074d48`。保留全部 84 个 Git blob 与从 v2.0.0 发布包校验恢复的 `supplements/MaxDetLean/evidence.zip`。对两个补充目录执行 `python -B supplements/restore.py`。
- 已重新执行 `python -B verify_release.py` 与 `python -B supplements/MaxDetLean/run.py --maps`，见 `logs/release.log`、`logs/maps.log`。双向证书 7,755 与 2,158,958 项。此项不验证枚举对所有符号矩阵的覆盖。
- 2026-12-25 18:01:28 UTC 已核实 Linux Lean 4.36.0，release SHA-256 为 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`。Mathlib 锁定 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。18:03:19 UTC 启动 32 模块的严格编译、内核重放与对照，见 `logs/baseline-lean.log`。
- 基线明确未闭合的两个目标为 `Exact.Optimal 27 13293406466724593664` 和 `Exact.Optimal 29 1188957517256767569920`。其中前者为数值最优性，论文 27 阶等号结构还需另证。旧 `Exact.Light.reduce27` 和 `Exact.Light.reduce29` 均依赖全量配对测试，在 `Closure/RESULT.md` 明列。论文的计算机辅助证明与这两个待证前提不可混同。

## 本轮方向

- 27 阶用有理数 Schur 补与秩一修正研究矩阵级例外边剪枝。负责代理的工具链工作记录自 18:00:09 UTC 起。
- 29 阶研究 (G-28I) 与 (H-28I) 的行空间对整批符号列的约束。将矩阵级定理、具体证书和外部扫描分别核验。
- 审计文献与直接重叠的受限类，区分预印本主张和机械核验。

截止本次条目，两阶均未取得无条件最优性构造。

## 第一批内核结果（18:44 UTC 记录）

- 上游 32 模块已经使用 4.36.0 严格编译。原始 Wide27 整块计算在本机因资源中止。保留未改动的上游文件，新增 [分片版本](adapted/Closure/Wide27.lean) 和 [统一 diff](adapted/Wide27.diff)，以 8、32 个子证明代替两处大归约。输入与两条定理声明逐一相同，见 `python -B research/adapted/verify.py` 和 `logs/wide-inputs.log`。独立重放已经通过分片版；全基线重放进行中。
- 27 阶已实编更强无条件上界与近峰稳定性。所有达到原记录的团形松弛候选中只有 Tamura 形可实现为有理 Gram。这里的团形条件不能省去。文件位于 `Order27/`。原始 3868 条候选中，2761 已找到显式规范同构，余 3867 条正在分片检查。
- 29 阶新无条件定理 `Exact.DoublePanel.bound` 和 `column_bound`。任何有 27 行或 27 列两两内积绝对值为 1 的 29 阶符号矩阵，普通行列式绝对值至多 `2^28 * 315 * 7^12`，严格低于记录。11 个模块见 `Order29/Panel/`，首次公理日志见 `logs/panel-first.log`。证明包含整系数秩二投影、两种零空间基、六种重数表及一轮支撑函数穷举。上游只排除了 28 行情形。
- 29 阶新的双侧方法。令 `t(G)` 为 `G−28I` 的最大等列类大小。若两侧是同一符号矩阵的 Gram，可交换方向令 `t(G)≤t(H)`。在 G 的小整数核中联动的行集 F 满足 `t(H)·|F|² ≤ ∑_{i,j∈F}|Gij|`。内核定理在 `Order29/Rectangles.lean`。外部试算单侧只余 1,995 个条目，尚需迁移证书。独立外部双侧交叉检查把 1,062,989 条压到 2,035 条，再用三阶矩排空；初版的统计还需复算。
- [文献复核](literature/AUDIT_zh.md) 覆盖命中、不同来源的证据边界和可复核脚本，不能据此宣称文献穷尽或全球首次。

截至此处，两阶最优性仍需生成覆盖或其他闭合论证。已核验的矩阵类和本轮试算都不等价于一个全局定理。

## 第二批内核结果（19:10 UTC 记录）

- `Order27.Extensions.upper_gap` 给出 `Exact.Upper 27 (2^26*204263954849)`。新结构桥 `Archive27.clustered_either_side` 将团形条件推广至任一侧，达到记录则两侧同时为 7,7,7,6。尚需证明非团形分支。团队正重放一阶删点覆盖子类。
- 29 阶 `Catalogue29.bulk_rejected` 与 `Catalogue29.sparse_rejected` 分别实编检验 1,059,191 和 1,801 个单侧证书。另 3 例可直接用 27 行定理。只对满足 `Smaller (gram X) (gram Xᵀ)` 的方向排除行侧，不能逐条宣称不可实现。剩余 1,994 条的单矩阵证书在编译。独立输入核对 `python -B research/verify_rows.py` 已完成各档案与原 1,062,989 条的比对，见 `logs/verify-rows.log`。
- 基线独立重放 31/32 已实过，`Closure.Final` 编译通过但在本轮两次共享内存条件下独立重放返回 -9，保留日志。后续拟独立降低并发重试。旧状态审计两阶均为 `optimalType=false`，见 `logs/controls.log`。
- 新方向为 29 阶构造真实生成覆盖，优先以规范化行列式 k 的自然阈值 `7^15` 研究所有符号矩阵。外部未验证一阶删点试算显示需处理 697 个 28 阶父节点及 37 个平方叶代表，正在设计无须信任外部消元及同构的证书。

## 第三批内核结果（19:47 UTC 记录）

- `Catalogue29.Archive` 于 19:30 UTC 实编完毕。首轮公理审计见 `logs/catalogue-first.log`。档案计数 1,062,989，`archive_rejected` 和 `no_pair` 不需要外部前提。前者针对 t(G)≤t(H) 的方向，后者排除同一符号矩阵的两个 Gram 同时属于档案。任一侧可置换时由 `Coverage` 明确量化，见定理原文。最优性接口 `optimal_if_covered` 仍有一条前提。
- 27 阶已在内核证明有高行列式的矩阵至多一对例外项。另一方向正在将单删点后团形的生成覆盖、档案归属与可实现性联结。
- 29 阶 `Upper29` 采用整系数 Schur 补与同行交换规范序的逆向生成证明，正在逐页内核编译。目标为无前提排除归一化因子 k≥7^15，严格高于记录 320·7^12，仍需处理两者间剩余区间。
- 结构方向新增 `Panel26`。26 行内积均为 1 且具有常数列时，余空间可分为两个不交的 14 元支撑与第三个特殊方向。立方包络法及三行体积恒等式已实编，正在联结与研究无常数列分支。

## 第四批内核结果（19:57 UTC 记录）

- 19:47:54 UTC，`logs/catalogue-replay.log` 的 90 个模块通过独立重放。
- 19:57:13 UTC，`Upper29.global : Exact.Upper 29 (2^28 * (7^15-1))` 编译成功。公理见 `logs/generation-join.log`，只有 propext、Classical.choice、Quot.sound。125 个证书页经过 Lean 内核逐页计算，无外部覆盖假设。独立重放于 19:57 UTC 启动。
- `Upper29.above_record` 精确量化剩余区间 `320·7^12 < k < 343·7^12`。本定理同时排除了该归一化因子在上端恰为 7^15 的情形。该区间中的候选尚未通过全局生成证明覆盖。
- 26 行的常数列分支已完成 `Panel26.constant`。无常数列分支已完成 `Panel26.Anchor.Frame.factor` 与 `split`，通过互补子式给出整数秩一分解和两个整仿射解。正在联结有限分类与终端界。

## 第五批内核结果（20:25 UTC 记录）

- `research/regenerate.py --upper --archive` 已从头重生并比对 Upper29 的 125 个步骤文件和 8 个节点/联结文件、Slices 的 27 个文件、Direct 的 40 个文件。日志 `logs/regenerate.log`。针对 alignment.bin.gz 比对的是解压后字节。
- `Panel26.sharp` 已通过内核，见 `logs/panel26-first.log`。在达到 Solomon 值的 29 阶符号方阵中，任一侧两两内积绝对值为 1 的指标集至多 25 元。上游原见证的同一组 25 个指标在行侧和列侧同时达到。该 25 元极值与全局行列式最优性是不同命题。
- 加强版 `Panel26.Hull.exact_panel` 给出全部 26 至 28 元此类指标集条件下的精确行列式最大值 `2^28·315·7^12`。最优例同时有 28 行和 26 列，26 行常数列分支严格更小。相关独立重放正在进行。
- 27 阶 `Order27.Duo.upper` 将此前无条件上界进一步替换为 `2^26·203711811596`，给出删一只顶点仍不成团形时的松弛精确峰值。
- 启动 25 行常数列结构的离散投影证明。25 行不带常数列时原见证可达 Solomon 阈值，不能再给出一般的严格小于结论。

## 第六批内核结果（20:46 UTC 记录）

- 20:37:46 UTC，Panel26 主线 22 个模块和最终 Result 均通过独立重放，见 `logs/panel26-replay.log`、`logs/panel26-final-replay.log`。另有 Hull 强化分支由相应作者重放。
- 20:44 UTC，`Panel25.strict` 与 `Panel25.at_most` 已通过编译。任取一列删去后，若存在 25 个两两正交的行，则行列式绝对值严格小于 Solomon 值。转置情况下结论相同。因此达到该值时删一坐标后的正交行（或列）至多 24 个，本条没有宣称 24 可达。证明把 25 行补全为 28 阶 Hadamard 的 28 行，投影余下四行，应用奇偶格上的分段线性代价与端点消元。首次审计见 `logs/panel25-first.log`。22 个模块的独立重放已启动。
- `Order27.Balance.equality_iff`、`sharp` 与 `sign_bound` 已编译。对所有正整数 h，在 n=4h+3 的算术正定松弛中证明经典 Ehlich 极值及等号轨道，并专门化出符号矩阵平方行列式上界。松弛解不必来自符号矩阵。
- 29 阶拟继续把覆盖的范围从高阈值移至结构条件下的原阈值。初步精确整数试算显示：若归一化 Gram 减去 28I 后至多五种行，则满足平方、前缀行列式和板大小条件且达到纪录的只有四组压缩数据，其中一组与原见证一致。须另行验证结构覆盖、四组终端及等号关系。

## 第七批内核结果（21:14 UTC 记录）

- 20:50:22 UTC，`Archive27.Main` 实编闭合了给定 3,868 条档案中可实现的下标恰为 2761 的命题。它要求给定一个档案下标，尚未证明所有其他符号矩阵均可在该档案找到。独立重放分批进行。
- 20:58:19 UTC，Panel25 的 22 个模块通过独立重放，见 `logs/panel25-replay.log`。
- 21:06 UTC，`Types29.sharp`、`precise`、`rigidity` 实编完成。对所有行积和列积均为正的 29 阶符号方阵，只要任一侧 Gram 减 28I 后至多五种行，行列式绝对值的最大值即为 Solomon 值。达到该值时两侧均恰五种行，块大小 18,4,3,3,1。两侧 Gram 和相对的块和满足 `SolomonFrame`。该定理没有分类实现块和的所有符号阵。证明在 333 个有序整数分拆上覆盖所有压缩矩阵，精确平方、主子式、独立集等测试仅余四组，排除了 323、328、335 三组。审计见 `logs/types29-first.log`，25 分页和汇总的编译及重放见 `logs/types29-scan.log`。
- 21:09:53 UTC，`Order27.Four.deletion_rigidity` 与 `deletion_iff` 已严格编译，覆盖到达记录的符号矩阵中任一侧一次删除可成团的全部情形，68 条标签全部接到实际证明。27 阶外部重算 135 个生成文件逐字节相同。
- 正在推进 29 阶恰有六种行的压缩分类。初步整数试算有 41 组应检查的叶，初步的二次矩筛选显示 41 组均不可行。此阶段仍是探索结果，尚待证明覆盖与终端排除。

## 第八批内核结果（21:41 UTC 记录）

- 21:24 UTC，六类 41 个候选的二次分离证书全部实编，21:29 UTC 完成此分支独立重放。用整系数二次型将能量壳与压缩列值应满足的二阶矩分离。所有候选的第六类均为单点，逐列改变整体符号使末坐标为 1 后只需验证一半的网格，见 Six29.Shell。
- 21:38:53 UTC，六类 454 个有序分拆的 50 页搜索和汇总实编通过。21:41 UTC，`Six29.no_six`、`precise`、`sharp`、`beyond` 首次内核核验成功。任一侧 shifted Gram 至多 6 种行的归一化符号阵，达到记录即两侧恰 5 种，且满足 SolomonFrame。因而任何严格超越者归一化后两侧均至少 7 种行。首次审计见 `logs/six29-first.log`，独立重放 B00 遇共享内存压力返回 -9，拟降低并发重试。首轮搜索发现整数 Newton 在 u²−1 的二周期问题，已把近似结果经严格上下界校正，当前版本 50 页全部由内核验过。
- `Overlap.twins` 给出任意阶 n、任意正整数移位 d、任意符号矩阵的双侧秩约束。若 XXᵀ−dI 与 XᵀX−dI 各有 f 与 t 个相同列，r 为前者在有理数域的秩，且 f,t 非零，则 d(f+t+r) ≤ d(n+2)+ft。无归一化或非奇异条件。专门化 n=29,d=28，两侧均至少 19 个相同列则 r≤5，均至少 23 个则 r≤3。见 `logs/overlap-first.log`。
- 上述结构性进展均没有消去最后的全局覆盖前提。两阶严格最优性未获无条件证明。

## 4 小时检查点边界（21:54 UTC 记录）

- Anchor 研究从 21:46 UTC 起推进，目标为 29 阶阈值处大重数与低秩的联合排除。这里的秩指 shifted Gram 在有理数域上的秩，所有界都保留归一化条件。
- 截至本检查点，上面八批结果不依赖新实验。额外编译成功的文件有 Overlap/Divisibility.lean 与 Overlap/Cone.lean。后者在重数 23、秩至多 3 时建立普通行的二分图约束。
- 此时的 Overlap/Steps、Cost、Exclusion 和 Pivot 目录均应视作在编写或局部验证中的源码。Pivot/Kernel 已实编，首个高开销页已通过。未在本检查点声明其整个目录通过。最终核验范围请依正式交付的日志与总结。

## 第九批内核与外部核对（22:46 UTC 记录）

- 21:57 UTC，`Overlap.Steps` 实编。若 29 阶移位 Gram 的有理秩至多 4，行列式绝对值达到 Solomon 值，则只可能取 `2^28·q·7^12`，q 为 322、329、336 中的一个。因此记录等号必有秩至少 5。若秩至多 5，在同一假设下 q 为 320 至 342 的整数。这些离散化均有秩条件。
- 22:02 UTC，`regenerate_compression.py` 再生核对 Types29、Six29、Pivot 三批生成文件，见 `logs/compression-regenerate.log`。22:25 UTC，`Overlap.Consequences` 实编双侧 23 元类的排除和一般的奇数重数代价。22:31 UTC，`Pivot.Bridge` 完成。22:45 UTC，Pivot 的 54 页和 `Checked` 总结逐一内核通过，`checkedThree` 与 `checkedFour` 仅依赖 propext、Quot.sound。此时最后与矩阵定理的合并入口 `Order29/Residual.lean` 尚待正式编译。
- `pilot/align.py` 解释了 343 阈值处 Lean 的 37 个平方叶与原 C++ 输出 29 个条目的差别。对 Lean 叶重算整数 Bareiss 主子式及同样 15 个素数的局部符号，恰排除 0、2、3、4、5、10、11、13，余下两表互有逐元素验证的显式置换，见 `logs/pilot-alignment.log`。这项外部对照不是 Lean 的前提。37 叶全部已用直接方法处理。
- 开始独立证明方差与行列式阈值的关系，以及低秩的整数分解。方差不等式的文献背景为 [Burt Rodin](https://arxiv.org/abs/1409.0162)。截至此条，Energy 与 Trine 仍属测试中材料。更早出现的工作区内存压力已使部分 Mathlib 进程冷启动需要十多分钟，正在串行安排。

## 第十批低秩结果与内核证书（23:30 UTC 记录）

- 新的 [29 阶低秩定理](Tetra/README.md) 采用与百万条档案无关的直接参数化。对所有满足 rank_Q(XXᵀ−28I)≤4 的 29 阶符号矩阵，绝对行列式精确最大值为 `2^28·315·7^12`，等号只能发生在秩 3。归一化后，等号的 Gram 类型对在交换两侧下恰有两种，每种都给出了显式见证。符号阵本身的等价分类对应 28 阶 Hadamard 矩阵与满足相应和条件的三列标记，不能把两种类型对误作只有两种符号阵。另一篇 [初等证明](Tetra/minimum.md) 处理低秩下界，允许 X 奇异，给出所有 29 阶符号矩阵均满足 rank_Q(XXᵀ−28I)≥3。
- 上一项完整结论目前是数学论证配合外部精确程序。独立的严格阈值扫描中，C++ 和 Python 对 23,090 个终端的坐标和行列式值逐字节一致，Python 逐一重算 29 阶 Bareiss 行列式。全量扫描覆盖到等号，共检验 434,906 个非平坦终端，307 项加上 5 项平坦解，归约为 67 种移位 Gram。代码及原理均在 Tetra 目录。
- 23:29:28 UTC，`Tetra.finite_shell` 经 Lean 4.36.0 严格编译。67 个显式输入上的 4,489 对有向组合，经过双向二阶矩必要条件检验，精确余下 (10,24)、(21,24) 及其反向。主定理公理仅 propext、Classical.choice、Quot.sound，见 `logs/tetra-finite.log`。这里的形式化范围仅包括给定清单的有限算术，不包括对任意符号阵的归约与清单生成覆盖。较早的 `Trine.Arithmetic` 也已独立实编。
- 目前共享机器内存压力未缓解。两个阶数的末端汇总文件仍在尝试 Mathlib 冷启动。未实编的汇总接口不作为已验结果。两阶全局最优性均未在本项目中无条件闭合。

## 第十一批矩阵接口（23:46 UTC 记录）

- 23:40:58 UTC，`Order29/Residual.lean` 严格编译成功（冷启动等合计 2,499.9 秒），公理和类型见 `logs/final-29-build.log`。`Pivot.large_rank` 在达到 Solomon 值的归一化符号阵上证明，一侧移位 Gram 有至少 21 个相同列则移位秩至少 5。`Pivot.twenty_one_other` 将另一侧任意等列类限制到 19，若首侧有至少 25 个相同列则另一侧至多 8 个。
- `Order29.optimal_iff_empty` 表明最优性等价于一个明确的空集问题。严格超越者若存在，可取行侧最大等列类不大于列侧，该行侧不在档案中，两侧各至少 7 种移位行，面板与删列面板分别至多 25 与 24，较小一侧最大等列类至多 20，若达到 19 则归一化因子只能是 q·7^12 且 321≤q<343。空集结论尚未证明。`Order29.optimal_if_empty` 的实测审计为 `optimalType=false standardAxioms=true binders=1 bodyOptimal=true`。
- 23:38:41 UTC，`Tetra.order29` 将 67 型的有限真值表连接到任意满足两侧清单归属的归一化 29 阶符号矩阵。23:39:44 UTC，`Tetra.equality_sums` 以第三矩区分两个在前两阶矩上相同的候选和向量。23:41:51 UTC，`Tetra.exact_pairs` 将 Williamson 和 Paley 两个 29 阶见证的 4 个 Gram 逐项验入，得到给定两个清单成员可实现当且仅当它们是此前所列四个有向类型对。23:45:20 UTC，`Tetra.Inverse.inverse` 严格通过，从任一实现恢复 28 阶 Hadamard 矩阵及其指定三列，并得到保留列和 -4、-12。见 `logs/tetra-{matrix,reverse,witness,inverse}.log`。这些定理现在已覆盖矩阵到算术的桥接，仍需对所有符合秩和阈值假设的矩阵证明 67 型生成覆盖。

## 6 小时检查点边界（23:55 UTC 记录）

- 23:46:35 UTC，独立分支的 [等号类核验与双向索引](Tetra/independent/Marked/README.md) 完成。使用 28 阶已知 487 类分类及标记双射，低秩等号矩阵在允许转置的 HT 等价下共 819,510 类，不允许转置的 H 等价下 1,639,020 类。前者分 771,410 和 48,100 类。轨道完整计数与反向查表属外部精确计算，依赖已有分类。独立 [宽扫描](Tetra/independent/WIDE.md) 与初始 67 项逐分量吻合。
- 23:49:47 UTC，`Energy.Result` 和 `Trine.Result` 首轮实编通过。由正数乘积与谱方差的约束、最小代价锚点、整系数双曲型分解以及五个整数矩的有限检验，`Trine.four` 已无档案条件地证明达到 Solomon 值的归一化符号阵在有理数域的移位秩至少 4。具体预算见 `logs/final-energy-build.log`。23:50:09 UTC，Tetra 的 Finite、Matrix、Reverse、Witness、Inverse 五模块均通过独立内核重放。
- 23:53:06 UTC，27 阶 218 个模块全部严格编译。最强已核的无条件上界为 `Order27.PairBound.upper : Exact.Upper 27 (2^26 * 203133168717)`。`Order27.optimal_if_empty` 的审计为 `optimalType=false standardAxioms=true binders=1 bodyOptimal=true`。双侧残余定义见 `Order27/Residual.lean`。
- 此检查点 `Tetra/Link.lean`、`Result.lean`、`Sharp.lean` 已试验性通过 Lean 前端，尚待独立使用直接模块构建命令确认。未在该检查点将其报告为正式实编。最终核验范围以交付报告和原始日志为准。

## 第十二批严格低秩定理及总审计（2026-12-26 00:18 UTC 记录）

- 00:04:27 UTC，增强的 `Trine.panel`、`Trine.four` 严格构建通过。改用三维谱预算和所有面板的代价下界，将讨论阈值由 320 放至 315，严格有限域从 d≤3、b≤51 缩为 d≤2、b≤31。最后 753 组整数矩无一给出需要的四个平方值，见 [说明](Trine/README.md)。
- 00:06:54 UTC，第一版秩三最大值定理通过直接 Lean 编译。00:07:05 UTC，更强版本 [Tetra.Sharp](Tetra/Sharp.lean) 通过。原 Link、Result、Sharp 三文件合并，加入双侧等号结论。对所有 29 阶符号矩阵，无规范化或归档条件，仅假设 rank_Q(XXᵀ−28I)≤3，则 |det X| 的精确最大值为 2^28·315·7^12。达到此值时秩恰为 3，两侧都含至少 26 个两两内积绝对值为 1 的指标。标准三公理见 [直接编译输出](logs/final-sharp.log)。秩≤4 的 `four_sharp_if_covered` 留有且仅有一条 67 型生成覆盖前提。
- 00:09:52 UTC，[Order27 最后一组重放](Order27/logs/replay/E.log) 通过。此时该目录的 218 个模块全部二度内核重放，含 Residual 的 1,087 个声明。
- 00:10:01 UTC，[总审计](logs/headline.log) 在已构建对象上实际运行通过，逐项打印了 37 条公理依赖。两阶 `optimal_if_empty` 均为 `optimalType=false standardAxioms=true binders=1 bodyOptimal=true`。Lean 返回 0，附加的 `--require-optimal` 门槛按预期返回 1。
- 00:17:41 UTC，[双侧重数 18 的完整外部计算](Joint/README.md) 通过。达到 Solomon 阈值的规范化 29 阶符号矩阵，两侧最大移位等列重数的较小者至多 18，达到 18 时两侧必同为 Solomon 型，行列式绝对值等于原记录。秩 4 至 6 的 1,272 个单侧输入全部重算 29 阶行列式，7,952 对必要组合和 2,801,978 个规范化和向量仅余 Solomon 自配对。秩六部分反序择基并改用另一行列式递推，145 种键完全相同。结论仍含 Lean 之外的枚举和矩检验。已形式化的上限 20 仍独立有效。

## 第十三批独立重放及联合重数（2026-12-26 00:42 UTC 记录）

- 00:18:51 UTC，Upper29 的 144 个模块已全部另行内核重放。前三份日志按完成的目标计为 [98](logs/generation-replay.log)、[43](logs/generation-rest-replay.log)、[3](logs/generation-end-replay.log)。其中最后三个目标于 00:16:19 UTC 先行完成。00:21:21 UTC，Order27 增补的 Frontier 完成独立重放，该目录此后合计 219 个模块。
- 00:24:35 UTC，[20 个联结模块重放通过](logs/advanced-replay.log)，包括两次独立工作的六类、三秩和面板接口。先前合并批次中 `Closure.Final` 再次遇到信号 9。保留 [较早的尝试](logs/advanced-attempt.log)，单独重放失败不更改该上游模块已实编的记录。
- 00:25:02 UTC，[Joint.Sum](logs/joint-sum.log) 实编完成。00:29:45 UTC，[单侧多数类外部精确枚举](logs/joint-majority.log) 完成。两侧最大等列重数之和达到 35 时，移位秩至多 6 的推论已在 Lean 中证明。外部论证进一步排除了规范化、达到 Solomon、移位秩至多 6、单侧至少 15 个相同移位列且有至少七个不同移位行的情形。1,657 型中有 461 型由六类定理解决，余 1,196 型给出完整分离证书。00:31:12 UTC，[新的全盒复算](logs/joint-separators.log)完成，改用相反消元次序、有理数及展开到 29 阶的逆矩阵恒等式，独立核对两个证书表。这两步仍是外部计算。
- 00:36:46 UTC，[Joint.Universal](logs/joint-universal.log) 严格通过，无外部前提成立的联合重数上限为 40。00:38:38 UTC，[三个 Joint 模块](logs/joint-replay.log) 另行重放通过。先前 `Joint.Sum` 的单项重放已输出 passed，因持续内存压力而在清理阶段中断，保留中断说明。后续三项干净重放亦包含这个模块。
- 00:40:17 UTC，整除专项 [Joint.Divisibility](logs/joint-divisibility.log) 实编，00:40:46 UTC [重放](logs/joint-divisibility-replay.log) 完成。任意归一化最大行列式若被 $7^{13}$ 整除，商限于 46、47、48。每个商上的可达性和取向已固定的残余搜索存在性精确等价。尚未排除这三个目标，未证明最大值的 7 进赋值。
- 00:41:30 UTC，[Full.lean](audit/Full.lean) 在一次 Lean 调用中导入全部 945 个本地矩阵模块，输出见 [full.log](logs/full.log)。重点审计现在包括 50 条直接公理报告，两个全局接口仍各含一个未证明前提。00:41:56 UTC 前，对象、重放索引及源码依赖图完成复核。共 47,492 项独立导出依赖，另有 8 个无单独导出项的私有编译器辅助常量。核对到的所有公理集合均属于 propext、Classical.choice、Quot.sound 的子集。此处的统计不含历史顶层算术工程，也不把编译器元数据当作证明。

## 分工与计时

- 上层会话从 2026-12-25 17:58:36 UTC 起计，研究主控有记录的起点为 17:59:13 UTC。目标时段至 2026-12-26 00:58:36 UTC。交付时按先冻结源码、后制包、最后对压缩文件独立核对的顺序执行。制包后发生的事件不能回写到同一个已冻结压缩包。
- [27 阶分支](Order27/TIMELINE.md)于 18:00:09 UTC 开始工具链设置，于 18:02:34 UTC 开始 27 阶研究，在次日 00:36:00 UTC 结束。三个删除层及一般归约已在 Lean 通过。第四至第六层、诱导路径检验及外部进一步上界的证明级别见 [专题附录](Order27/deeper/README.md)。
- [文献和独立核验分支](Archive29/logs/independent.md)从 17:59:53 UTC 到次日 00:38:00 UTC。00:37:31 UTC 完成正式模块名 [Archive29.Census.Structure](Archive29/logs/structure-named-build.log) 的直接编译。两个归档研究目录共 181 份代码通过，分别有 68 份和 50 份另行重放。
- 各分支的墙钟区间重合，不能相加当作耗时。没有可靠的逐代理 token 计数，本项目不报告猜测值。GitHub 访问均为读取。没有推送或创建任何远程仓库状态。

## 交付核对（2026-12-26 00:44 UTC 记录）

- 00:43:41 UTC，先前单项重放被终止的 [Six29.Scan.B00](logs/six29-B00-replay.log) 以批处理重放方式完成，独立核验用时 98,820 毫秒。已带当前源哈希核对的研究模块重放共 654 个。该计数不包含历史上游模块的另行重放。
- 00:43:51 UTC，再次通过 GitHub 只读接口核对公开仓库元数据及固定提交 README 内容，15,041 字节完全一致。[记录](../source-record/connector-recheck.json) 不保留与当前账号相关的权限。
- [离线一致性核对](logs/consistency.log)重新生成了拓扑依赖清单和二次重放索引，逐项比较 945 个模块的源码摘要及全部 50 条直接依赖报告，两个全局接口均保留一条前提。该检查不调用 Lean。

- 00:46:29 UTC，使用 [常规模式](logs/full-regular.log) 再次导入全部 945 个本地模块，实测正常成功退出。两次结果中的定理正文和公理依赖一致。只有可选的无条件全局最优性门槛返回非零状态。

## 冻结记录

2026-12-26 00:47:35 UTC，研究主控完成源代码、证书与报告的最后一次编辑，转入 ZIP 制作与解压复核。只有清单文件会由打包程序在项目内生成。后续核对工作在项目目录外完成。
