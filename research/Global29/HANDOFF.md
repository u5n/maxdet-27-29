# 第二轮 29 阶结构证明交接

本目录的结果服务于原始目标 `Exact.Optimal 29 1188957517256767569920`。完整论证还需要 `Cover` 产生的覆盖与每项终端检验。请以主项目最终定理的完整类型、内核日志与公理输出判断全局闭合情况。这里的通用筛法与部分核心排除都不能单独推出原始最优性。

## 如何核查

- [APPLICATION.md](APPLICATION.md) 给出数学说明、输入输出约定、失败试验及复现命令。
- [FILES.tsv](FILES.tsv) 逐项记录本目录交付文件的相对路径、用途、字节数、SHA-256。清单自身和 Python 缓存不列入。
- [logs/index.tsv](logs/index.tsv) 是当前 375 个 Lean 模块的源码摘要与严格编译记录。日志中原已保存的对象摘要一并列出。对其余模块，本次检查了对象存在性与源码摘要，没有追补未经当时记录的对象哈希。
- [logs/timeline.tsv](logs/timeline.tsv) 逐模块给出本次收录的成功编译起止时间和分类。时间来自当次构建日志。多进程时间段可能重叠。
- [logs/axioms.tsv](logs/axioms.tsv) 汇总原有成功日志中逐名打印的 77 项声明。每项仅列 `propext`、`Classical.choice`、`Quot.sound`。对每个声明的完整类型，按该表的日志名打开对应 `.log`。此表不代表逐项打印了全部辅助引理。
- 记录来自 Lean 4.36.0，命令均使用 `-j1 -DElab.async=false -DwarningAsError=true`。生成器只提议输入，严格证明均由 Lean 内核检查。运行 `python -B Global29/audit.py --artifacts --write Global29/logs/index.tsv` 可对本机输出目录核对对象，再运行 `python -B Global29/manifest.py` 可重建两个索引和总清单。从只含源文件的归档检查时，省去 `--artifacts`。

## 使用范围

以下分组按 [manifest.py](manifest.py) 中指定接口及其在本目录的导入闭包划分。一个模块若给多条路线共用，仅计入最先匹配的组。这种归类方便读者查找文件，不能据此推断全局定理实际使用了每条引理。

| 组 | 严格编译模块数 | 用途 |
|---|---:|---|
| `core-results` | 287 | 秩定向、26 点筛、12 条匹配边、八组大型匹配、局部算术、Jacobi、增秩和短奇向量 |
| `independent-47` | 2 | 47 号的独立双边核验，可与直接终端路线对照 |
| `column-method` | 8 | 通用的列型分离证明和 6680 号几何数据，尚缺该实例的完整分离核验 |
| `older-orientation` | 78 | 旧定向余下的 5 个通用模块和 73 个旧页，整表未核验 |

共 354 个未计入编译范围的 `.lean.gz` 文件。旧定向含 335 个未核验页与 `Price26`，列型路线含 16 页、`Column6680`、`Schur6680`。解压或运行完整生成器会将它们放回源码形式。若只做归档重放，请使用 `regenerate.py` 的临时目录模式，避免误作已完成模块。

## 建议重点审计

以下声明统一有 `Global29.` 前缀。

| 编译通过的 UTC 时间，均为 2026-12-26 | 声明 | 最重要的条件或结论 |
|---|---|---|
| 05:13:10 | `orient`、`Fits.strict` | 每个符号矩阵至少有一个方向满足全体矩形秩限制。严格版另需锚点和宽度条件 |
| 05:19:01 | `Mark.impossible` | 核验通过的秩证书，与实际放置及所选方向矛盾 |
| 05:49:46 | `Matching.no_rows`、`Matching.reject44` | 无须目标下界即可排除 44 号精确排列 |
| 06:06:39 | `Screen.safe`、`Screen.alive` | 单边筛与空掩码排除使用已核验的消元页 |
| 06:51:46 | `reduce26` | 已有 `bank26` 成员和 `Fits` 条件时定位到 `fit26`。204 页核验于 05:19:19 至 06:51:23 通过，见 [ranks.log](logs/ranks.log) |
| 06:58:03、07:06:37 | `Schur.reject` 及末尾为 8、11、41、43、48、51、92、93 的 `Schur.reject*` | 需要 `Candidate`、全局最大 27 点主块、实际编码和严格超过目标平方 |
| 07:14:37 | `Jacobi.alive` | 候选的 27 阶主式及任一新增点不能触发 Jacobi 排除 |
| 07:25:35 | `Branch.safe` | 在所选方向上核验 108 位增秩筛 |
| 08:13:45 | `Short.alive` | 符号矩阵、候选、旧块放置、新边界编码成立时，真实新行不能触发该奇向量筛 |
| 08:15:19 | `Schur.reject47` | 条件与上述双边排除相同 |
| 08:46:00 | `Column.exclude` | 仅为通用结论。需 `legal`、`prune`、`finish` 三项真值，另需符号性和旧行等式 |

## 资源与遗留

当前收录的最早一次严格构建开始于 04:22:24 UTC。最晚一次成功构建结束于 08:46:14 UTC，即仅核验 6680 几何条件的 `Column.legal6680`。上述均为 2026-12-26 当日记录。08:47:58 UTC，10 步一页的第 0 页在 `-M1600` 下超出内存，见 [column-cuts.log](logs/column-cuts.log)。此前 08:32:20、08:41:48 启动的两个整文件试验均被终止。旧文件根据同一输入还原到 [column-trials](logs/column-trials/) 目录，两个 `.txt.gz` 解压后的 SHA-256 与相应失败日志逐字相符。单步诊断只试算了第 0 页的第一条，不计入完整声明。专门针对 6680 的列型路线在此停下，由主项目另用直接终端核验。复查本路线时请区分外部整数证书、通用 Lean 定理、单项已核验几何条件和未完成的实例证明。

早先的 `Catalogue29.Smaller` 与这里的 `Fits` 是不同的转置选择。没有证明同一方向同时满足二者。旧路线第 73 页最后一个已核验地址为零基 4671，07:30:11 UTC 后未继续该路线。即使存在未完成的旧表，也不影响 `reduce26` 对新表的证明范围。

## 来源及归属

1. 原始见证、原有机助主张与这轮 Lean 核验的责任范围各自独立。29 阶下界见证归于 Bruce Solomon。[Brent 的 29 阶档案](https://maths-people.anu.edu.au/~brent/maxdet/order29/) 记为 2002-07-06，[Orrick、Solomon、Dowdeswell、Smith 的论文](https://arxiv.org/abs/math/0304410) 记述了 29 等阶的新下界。上界背景见 [Brent、Orrick、Osborn、Zimmermann 的论文](https://arxiv.org/abs/1112.4160) 第 7.1 节。不得据整除模式只检查少数整数倍。
2. 机助计算及论文署名按[基线 README](../../README.md)与[本地原文](../../paper/main.tex)。Haozun Huang 为仓库引用的作者及 [Hexagon 2612.06134v1](https://hexagonmath.org/2612.06134v1) 所列贡献者。该平台另列作者模式和理解程度，详见[前轮文献核查](../literature/AUDIT_zh.md)与[本轮增量](../literature/round2.md)。[Zenodo 2.0.0](https://doi.org/10.5281/zenodo.25535709)、该预印本及本地同版论文不应计作多份相互独立的结果。
3. 已有论文第 3 节处理主式覆盖和边界配对，第 4.1 节讨论局部不变量与末两个枢轴，第 4.4 节处理单侧投影二次矩，后者引用 [Ali Uyar 的 23 阶工作](https://doi.org/10.5281/zenodo.25122096)。本轮局部判据在 Lean 中复用同轮 `Global27` 的算术接口。列型分离的动机也见前轮核查中对 Uyar、Sanchez 方法和整数分离的讨论。本目录将这些背景与具体的秩方向、余二维平方约束、整数消去和短奇向量证书分别列明。没有为这些技术断言优先权。
4. 2026-12-26 08:50 至 08:53 UTC 补查公开索引及讨论，使用标题、`maxdet-27-29`、`Huang`、`Solomon` 和 Lean 等词，并检查 MathOverflow 和 Lean 论坛的公开网页索引。[Leaps 的 29 阶记录页](https://leapsinbounds.org/constants/hadamard-maxdet-29/) 区分下界构造及文献上界。本次未定位到可把这些 Lean 结果归于某篇论坛发帖的材料，未把讨论帖当作已证定理。该项仅限实际取得的公开内容，Hexagon 原页本次直读未成功，平台字段依据已经保存的核查记录。未命中不能推定不存在其它工作。
