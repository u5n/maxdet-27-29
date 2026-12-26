# 独立核验分支的交接记录

工作分支为 `literature`，起始记录 2026-12-25 17:59:53 UTC。时间按墙钟计，包含等待前置模块、暂停并行复验和整理材料的时间。各任务有重叠，不将区间相加作为运行时长。下表除末段外均为 2026-12-25 UTC。以下结果均在本地工作区产生。

| 时间 | 完成内容与复核入口 |
|---|---|
| 17:59:53 至 18:09:55 | 第一轮[文献核对](../../literature/AUDIT_zh.md)，之后按专题补查原始文献。 |
| 18:39:49 至 20:50:22 | [Archive27 主批](../../Archive27/logs/build.log) 92 模块，覆盖给定清单中 3,868 个矩阵的可实现性判定。 |
| 18:49:52 至 20:06:40 | [Archive29 归档部分](replay.log) 的 50 模块严格编译及另起进程重放，排除 1,994 个有固定编号的矩阵。 |
| 19:22:36 至 19:23:15 | [Upper29 的 37 个终端](../../Upper29/Terminal/check.log) 严格编译及重放。 |
| 20:06:41 至 20:33:54 | [26 行支撑函数证书](../../Panel26/Hull/check.log) 和[其余 8 个模块](../../Panel26/Hull/remaining.log) 严格编译及重放。共同证明中的完整分支与其余代数前提另见 [Panel26](../../Panel26/)。 |
| 21:25:25 至 21:29:42 | [Six29 叶端重放](six-replay.log) 通过 9 模块，对应 41 个终端。 |
| 21:38:12 | [Census.Structure 的合并源码](structure-build.log) 初次编译通过。 |
| 22:42:22 | [Archive27 归档重放](../../Archive27/logs/replay-batches.log) 完成至 P066。其后暂停，暂停中的等待脚本已退出。 |
| 23:09:36 至 23:11:12 | [低秩 23,090 个终端](../../Tetra/independent/rank4-full.log) 全尺寸整数行列式复核。 |
| 23:16:09 至 23:24:39 | [Solomon 对称性](packed-external.log)、[27 阶构造表](../../Archive27/logs/lines.log)、[Solomon 固定 Gram 外部枚举比对](census-switch.log)。 |
| 23:28:19 至 23:29:31 | [低秩等号区间审计](../../Tetra/independent/widecheck.log) 435,364 个终端、312 条命中、67 个规范类型。 |
| 23:43:53 至 23:50:20 | [标记等价分类](../../Tetra/independent/Marked/verify.log)、[反查](../../Tetra/independent/Marked/locate.log)、[全部代表核对](../../Tetra/independent/Marked/all.log)。 |
| 2026-12-26 00:04:08 至 00:05:22 | [最短跨类距离与图](../../Tetra/independent/Marked/distance.log) 完整脚本通过。 |
| 2026-12-26 00:30:02 至 00:37:31 | [Archive29.Census.Structure 正式模块编译](structure-named-build.log) 保存对象与 SHA-256，11 项定理均仅列出标准三公理。 |

## 证据边界

- [Archive27 分模块索引](../../Archive27/logs/evidence.csv) 记录 124 份源码的严格编译，以及其中 68 份另起进程的 Lean 内核重放。重放包括 Kernel 和数据模块 P000 至 P066。结构方向的 17 种角阵、31 种有序行列和分布和 21 种无序分布只在指定规范形中计数。
- [Archive29 分模块索引](evidence.csv) 记录 57 份源码的编译。逐模块核验范围见[本目录说明](README.md)。另起进程重放使用同一套 Lean 4.36.0 内核，不能据此声称有另一种内核实现复核。
- 归档的 Lean 判定只涉及明示条目。Python 和 C++ 对 gzip 文件、外部枚举、穷举轨道与提取见证的复算均属外部检查。本分支未以归档判定替代任一阶数的全局覆盖。
- [Solomon 普查](../Census/README.md) 在固定 Gram 内得 4,918 个 H 类、2,627 个 HT 类，与公开报道的类数相符。对称细分与三列标记的 [819,510 个 HT 类](../../Tetra/independent/Marked/README.md) 属于不同问题。后者针对低秩最大值，依赖已知 28 阶分类和等号双射。
- [跨类距离](../../Tetra/independent/Marked/Distance.md) 的下界是固定双 Gram、固定行列乘积规范化后的数学推导。四个显式矩阵给出的跨类上界，可独立于 28 阶分类用 `python3 -B research/Tetra/independent/Marked/pairs.py` 检查。全部邻居的图计数依赖 28 阶分类。


## 本分支结束记录

本分支交付文件的最后核对及停止写入时间为 2026-12-26 00:38:00 UTC。自起始记录共 6 小时 38 分 7 秒，包含等候资源时段。停止时本分支所有构建与外部核验进程均已退出。上级的总审计、打包和交付时间另计。
