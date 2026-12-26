# 27、29 阶最大行列式文献复核

检索于 2026-12-25 UTC。重点窗口从 11 月 25 日至 12 月 25 日检索时刻，首尾按自然日取整。用 $D(n)$ 表示符号矩阵最大绝对行列式，用 $g(n)=D(n)/2^{n-1}$ 表示归一化数值。下文“基线”专指 GitHub 的 [a3f20f3](https://github.com/u5n/maxdet-27-29/tree/a3f20f3894d70b7e2d891f12c4db428635447a51)，不对本包新增工作预作结论。

本轮直接命中两阶精确值的文献是项目自身。Zenodo 2.0.0、Hexagon v1 和仓库内论文是同一工作。Sanchez 的 29 阶结果只讨论受限排列，Brent 等的 29 阶结果是严格上界。检索结果不足以断言全球首创。三种主要证据应分开计数。

* **A** 表示可核验的形式化命题或被独立核查的指定构造。**A 报告**只表示项目给出形式化代码或报告，本文未复编外部项目。**B** 表示公开预印本或计算报告。**C** 表示尚需前提的推导。**D** 仅标出被明示更正或撤回的具体主张。审阅代码只说明声明及其范围。
* 显式矩阵和行列式等式只给下界。有限截断之上的全部候选都可排除，才可能给出上界。派生整除反例还需全局极值信息，或逐一排除区间内所有可能的整除值。
* 仅在 Hexagon 有可核对的作者模式与人工理解字段。其他平台未提供同名字段时一律记为“未取到”，不依据作者姓名推断。

## 直接相关的结果

| 资料与日期 | 强度与本轮核查范围 | 覆盖判断 |
|---|---|---|
| [Hexagon 2612.06134v1](https://hexagonmath.org/2612.06134v1)，2026-12-22 18:43:40 UTC，Haozun Huang 为贡献者 | B。站点 API 给出 `humanUnderstanding=some`、`authorshipMode=no-human-author-claimed`。正文定理 A、B 分别给出 $g(27)=546\cdot 6^{11}=198087192576$、$g(29)=320\cdot 7^{12}=4429211904320$ 的计算机辅助证明。27 阶等号时两侧规范 Gram 块大小均为 6、7、7、7。 | 直接覆盖论文主张。原文评论明确保留完整配对检查。 |
| [Zenodo 2.0.0](https://doi.org/10.5281/zenodo.25535709)，2026-12-22 18:23:41 UTC 入库，版本提交 [89790dc](https://github.com/u5n/maxdet-27-29/tree/89790dc59e175f336e86e7989763922fbd0067b1) | 同篇 B。总 DOI 为 [25514678](https://doi.org/10.5281/zenodo.25514678)，[1.0.0](https://doi.org/10.5281/zenodo.25514679) 于当日 05:59:06 UTC 入库，对应 [210bc51](https://github.com/u5n/maxdet-27-29/tree/210bc51a019d164642df2d69e860b082e0dae27e)。2.0.0 追加第二套枚举和双向置换核验。 | 相同数学归约的实现交叉核对，不能把两次枚举视作两份独立的 Lean 覆盖证明。 |
| [补充源码](https://github.com/u5n/maxdet-27-29/blob/a3f20f3894d70b7e2d891f12c4db428635447a51/supplements/Closure/Vanishing.lean)，2026-12-23 | C。查看 `Exact.Light.reduce27`、`reduce29` 及 `RESULT.md`。基线所需是 `Blocks.Checked rest27` 与 `Tree.testPairs (jobs29 0) = true`。A 报告适用于已证明的区间、覆盖与局部排除。 | 原始外部终端清单、第二枚举器清单和 Lean 自己的清单需要分别标识。 |
| Bryan Sanchez，[Zenodo 24660471](https://doi.org/10.5281/zenodo.24660471)，2026-11-29，总 DOI 24655332，配套版 24655333。[TeX 源文](https://github.com/Brsanch/hadamard-maxdet/blob/dfd4b8c2977d3cb16034eeb666c94e792b964a83/paper/hadamard_maxdet_algebraic_spectral.tex#L369-L443) | B。29 阶要求非对角绝对值只取 1、3、5，`tr(G²)<25697`，选定一点后其他特殊边组成匹配，且端点都与所选点的内积绝对值为 1。175 个非平凡低迹签名给出 44 个平方行列式排列，其中 11 个在归一化区间 `[320,329)·7^12` 内，作者给出局部不变量、列范数、同列型关系或整数分离证书。 | 只局部重叠。33 阶结果也限于 `G−J` 具有等权团块结构的一类。未见相应端到端 Lean 全局定理。 |
| Ali Uyar，[Zenodo 25122096](https://doi.org/10.5281/zenodo.25122096)，2026-12-12，总 DOI 25122095。[TeX 源文](https://github.com/aliuyar1234/verified-math-bounds/blob/446dcfe64dc98fa6cf2015844a116bbc12b0162e/179-hadamard-maximal-det-23/PAPER.tex) | B。报告 $g(23)=662671875$，遍历 432385 个候选并包括等号，另有对 3 模 4 阶数的稳定性估计。其文 §4、§5、§10 说明双剖面、列和矩条件及独立复核的边界。作者只称四条代数辅助引理用 Lean。 | 方法来源。可复用列型及相容性筛法，不能把 23 阶求解直接用于 27 阶。 |
| Brent、Orrick、Osborn、Zimmermann，[arXiv:1112.4160，第 7.1 节](https://arxiv.org/pdf/1112.4160#page=19)，2011-12-18 | 计算论文。19 和 37 阶最优，另称排除 9587 个 29 阶候选，得到 $g(29)<329\cdot 7^{12}$。当时只有 $322\cdot 7^{12}$ 是已给区间里的 $7^{13}$ 倍数，原文把整除性作为可能失效的模式。 | 历史上界。这里的严格不等号不能由纪录表的显示精度代替。 |
| [Brent 27 阶数据](https://maths-people.anu.edu.au/~brent/maxdet/order27/)，归功于 Tamura 2005-08-26。[29 阶数据](https://maths-people.anu.edu.au/~brent/maxdet/order29/)，归功于 Solomon 2002-07-06。另见 [arXiv:math/0304410](https://arxiv.org/abs/math/0304410)，2003-04-25；[arXiv:1112.4671v5](https://arxiv.org/abs/1112.4671)，2012-08-11 | 具体构造和分解。2003 年论文的 27 阶下界早于 Tamura 的提升。Brent 的随机分解与 switching 可寻找不等价实现。 | 覆盖见证来源。Gram 类型唯一和符号矩阵等价类唯一是不同命题。 |

## 窗口内邻近工作，按入库时间倒序

下表数字型 DOI 简写一律补前缀 `10.5281/zenodo.`。日期是 UTC 的 DataCite 创建日或明确标出的发布日期。引自摘要的结果未重新穷尽核验。涉 27、29 阶条目已在上表列出。

| 创建日 | 标识与作者 | 内容、形式化与重叠判断 |
|---|---|---|
| 12-25 | Marcel Koza，[25627304](https://doi.org/10.5281/zenodo.25627304) v1.2，同日 v1.1 25626128、v1.0 25624838，总 DOI 25624837 | B。45、53、55 阶构造下界分别为 `2^50·3^7·61^3·131^3·211^3`、`2^53·13^24·17·41`、`2^78·3^33·5^12`。摘要提及精确整数脚本。只相邻，无全局上界。 |
| 12-23 | Ivan Bešević，[25578849](https://doi.org/10.5281/zenodo.25578849)，总 DOI 25578848，[Hexagon 2612.06704v1](https://hexagonmath.org/2612.06704v1)，`mixed`、`some` | A 报告。见 [Witness51.lean](https://github.com/ivan-fr/hadamard-maxdet-51-lean4/blob/247e0fdb726ac2b7066ad8b59a8076b59388ab9c/lean/Hadamard51/Witness51.lean)。给出 `2^98·3^29` 的 51 阶显式见证，证明与转置不等价。可参考块 Gram 证书。**D 仅限纪录声明**。作者于 [12-24 的提交](https://github.com/ivan-fr/hadamard-maxdet-51-lean4/commit/247e0fdb726ac2b7066ad8b59a8076b59388ab9c) 明确撤回“世界纪录”，参见 [kgrey #2784、#3075 的时间线](https://leapsinbounds.org/constants/hadamard-maxdet-51/)。 |
| 12-23 | Scott Brown，[25573611](https://doi.org/10.5281/zenodo.25573611)，总 DOI 25573610，Issued 12-19 | B。公开核验回执称 101 阶下界 `7626·25^48·2^100`，未查到这条记录自身的 Lean 证明，未复核优先权。 |
| 12-14 | Ivan Bešević，[25198257](https://doi.org/10.5281/zenodo.25198257)，总 DOI 25198256，[Hexagon 2612.02071v1](https://hexagonmath.org/2612.02071v1)，`mixed`、`some` | A 报告。[Lean 项目](https://github.com/ivan-fr/hadamard-maxdet-records-lean4/tree/37360c4582eaf82947a2079c5b46da425e86c6fb) 给出 81、89、93、97、105、109、117 阶显式下界。109 阶涉及特定三规范构造中的过剩量极大，不能推广为 $D(109)$ 的最优性。与 mizopl 宣称的阶数有交集，未据此认定谁先。 |
| 12-01 | Yuta Kawakami，[24703446](https://doi.org/10.5281/zenodo.24703446)，总 DOI 24703445 | B。主张 `D(70)=2·68^35`，两种等号 Gram 类型。另读 [12-14 补充项目](https://github.com/kami9811/maxdet70-reproduction/tree/6ce7eeb7eff46d56d8b50e6de74c938505927e07)，其 Lean 部分仅含 `noIntermediate`、`profile`、`squareGap` 等局部整数步骤。可参考剖面传递，奇偶结构不同。 |
| 11-30 | Yuta Kawakami，[24686191](https://doi.org/10.5281/zenodo.24686191)，总 DOI 24686190 | B。主张 `D(34)=2^86`，先用有符号图约化，324 个尚未去等价的平方候选中 320 个由列约束排除，剩下四个达到记录值。未独立核定整体搜索，未见对应完整 Lean 声明。 |
| 11-29 | mizopl，[24651232](https://doi.org/10.5281/zenodo.24651232)，总 DOI 24651231 | B。1 至 120 阶构造目录与整数核验。项目论文采用其 [29 阶历史见证](https://github.com/mizopl/hadamard-maxdet/blob/4f1c7b55b558a1091c2480616ab59ceb5ced465c/matrices/literature_witnesses/n029.txt)。[12-19 快照](https://github.com/mizopl/hadamard-maxdet/tree/fdb51bce2818261870976035b3df76b0fa0ec71f) 也仅作界与构造的来源。 |

还有 [arXiv:2608.22518](https://arxiv.org/abs/2608.22518) 的多阶构造。Leaps 将 v1 记为 2026-08-23。该条 arXiv 网页本次未读取，查阅的是 [Math-AI-Caltech 的 09-07 仓库快照](https://github.com/Math-AI-Caltech/hadamard-maxdet/tree/1f4804f85e0c1fc026e33d13e164c050d0ae1b6a)，列出 51、103、107、111、115、119 阶。另见 [elijahsarte 关于 23 阶的记录](https://github.com/elijahsarte/aimath/blob/f1984ab66eae046401fb0d2bd647c1a151d8124f/HadamardMaximalDeterminant/RESEARCH.md)，其开头区分了算术 Lean 验证与矩阵估计的纸面推导。二者均不解决本项目全局覆盖。

## 六通道检索记录及局限

1. **DataCite**。综合标题变体及精确常数，按 `created` 降序，第一页容量 50，返回 31 条，其中 13 个总 DOI、18 个版本 DOI。每个总 DOI 的最新版本与旧版已合并。除上文各项外另有三组同名异题。Gaifi 的 10 阶拉丁方下界，12-25 更新 [25632819](https://doi.org/10.5281/zenodo.25632819)，12-10 初版 25070622，总 DOI 25070621。Perera 的 19 阶三次单位根行列式，12-20 [25434929](https://doi.org/10.5281/zenodo.25434929)，总 DOI 25434928，Issued 12-19。Jung 的参数反演和 D-最优设计，12-13 [25161711](https://doi.org/10.5281/zenodo.25161711)，总 DOI 25161710，Issued 12-14。三者均不满足本任务矩阵类别。
2. **Hexagon**。[按 maximal determinant 读取站点 API](https://hexagonmath.org/api/v1/works?q=maximal%20determinant&limit=60)，total=3，has_more=false。已列明全部三个版本的两个声明字段，表中 mixed、some 依次指作者模式、人工理解程度。还查看了 2612.06134 的署名、版本历史、正文入口与核验范围。只覆盖命中该词组的条目。
3. **OpenAIRE**。宽题名检索返回 1315 条，仅抽看首页 50 条。将 `dateofacceptance` 限于该窗口，唯一结果为 11-30 物流路径论文 [10.18860/cauchy.v11i2.44534](https://doi.org/10.18860/cauchy.v11i2.44534)，与本题无关。录用日期、提交日期与元数据采集日期不同。
4. **GitHub**。通过只读连接器查仓库、分支、文件树和正文，按各默认分支提交时间倒序整理。见 [github_queries.tsv](github_queries.tsv) 和 [github_heads.tsv](github_heads.tsv)。另查 openai/math 的 README，递归树读取未完成。anthropics/formal-math 路径搜索仅见通用同名主题。PalomarArchive 的项目名匹配不代表评审状态。只核阅本方向仓库，不纳入 Goldbach 与 ERH 核验站点。仓库名和描述的索引有延迟。
5. **arXiv**。按 `submittedDate` 倒序的联合查询返回 8 条，全部见 [channel_hits.tsv](channel_hits.tsv)。最接近的是 [2612.12148v2](https://arxiv.org/abs/2612.12148v2)，12-07 初投，研究 Fisher 信息的次模上界与分支定界。其集合选择目标不能直接取代符号 Gram 枚举的正定性和整数约束。
6. **专题纪录与形式化索引**。[Lemmata](https://lemmata.iol.berlin/lemmata.json) 快照 `9667ba70d01149d3e59acb6220e0ac04dd0e1eb8` 中 `maximal determinant`、`maxdet`、`D-optimal`、`4429211904320` 文本未命中；Hadamard 有异题命中。Leaps 的 [27 阶](https://leapsinbounds.org/constants/hadamard-maxdet-27/) 与 [29 阶](https://leapsinbounds.org/constants/hadamard-maxdet-29/) 均仍分别列构造下界、历史文献上界。该站能复核构造的出处，不能作为最新上界是否成立的裁判。erdosproblems.com 检索明确受 robots 限制，erdosproblems.ai 未取得可直接用于本题的条目。

若干参数化接口在通用网页索引中不可直读。初版三组检索词为 `Hadamard maximal determinant`、`D-optimal design Gram`、`4429211904320`。浏览器本地扩展不可用。公开站点实际返回的 DataCite、Hexagon、OpenAIRE 和 arXiv 查询另以 [queries.tsv](queries.tsv) 记录。按关键词匹配可能漏掉换标题、重写摘要或只更新旧记录的工作。DataCite 的 `created` 过滤无法穷尽旧 DOI 下的内容更新。本账本没有为任何外部项目重新跑 Lean。

## 可复核的下一步

**把 29 阶的整除反例单独列项。** 这是从论文和原存档导出的分析，不引用外部上界作 Lean 假设。用基线中已报的下界和上界，如果 $g(29)=q\cdot 7^{13}$，则 $46\le q\le 52$。若能证明任意符号矩阵都不能取这七个值，即可排除该整除模式。固定 $q$ 后，最后一步只需检验 `ef−z²=d·(q·7^13)²`，可提前用模数和平方剩余过滤。仍须证明生成路径覆盖，且每个预筛在所用假设下安全。

本轮用 [count_multiple.py](count_multiple.py) 逐行取整数平方根复查第一份严格超纪录存档。1,062,989 行中能被 $7^{13}$ 整除的有 1,318 行，约为总行数的 1/807。商从 46 到 52 依次为 1140、108、60、6、2、2、0 行。实测见 [multiple_counts.txt](multiple_counts.txt)。假设未来能独立形式化更强的历史严格上界，则只剩商 46。截至本次检索，原清单统计不能替代 Lean 的生成覆盖，也不能按 807 倍估算证明加速。

在仓库根目录运行 `python -B PATH/count_multiple.py order29.txt.gz`，将 PATH 替换为此文件所在目录。脚本只读该存档，不调用外部服务。

**把双侧矩筛留作后备，先试单侧整数分离。** 若所有被允许的列型 $s$ 都有 `c + Σ bᵢⱼ sᵢsⱼ ≥ 0`，而目标矩阵的类矩 $T$ 满足 `nc + Σ bᵢⱼ Tᵢⱼ < 0`，将每列的不等式求和就得矛盾。对子集先试模线性分离，失败时再求有理不等式并清分母。外部程序只提出整数系数，核验需覆盖全部允许列型。该思路可追溯到上述 Sanchez 和 Uyar 工作。验证给定行的排除、验证清单覆盖、验证等号 Gram 的唯一结构三项应分别报告。

## 附录：独立复算 29 阶星形加匹配子类

本轮独立实现 [spread29.py](spread29.py)，运行 `python -B spread29.py` 可重建 [spread29.txt](spread29.txt)。用 Sanchez 的签名和排列定义，配合原项目的模线性列矩方法。无需原始清单、浮点数或 Hasse 检验。这部分是有明确计算边界的复算，未编成 Lean。

把各行的负号个数调成偶数，所有非对角元都为 1 模 4。因而绝对值 1、3、5 分别对应 1、−3、5。令 `G=4A+J`，`A=7I+E`，其中 E 的非零边权为 −1、+1。c3、c5 计两种特殊边，迹条件恰为 `c3+3c5≤30`。本子类由一颗星、若干独立边和孤立点组成。星上两类边数为 p3、p5，令 p=p3+p5，m3=c3−p3，m5=c5−p5，u=28−p−2(m3+m5)。每个非负参数组只须检验一个排列，允许不同参数组代表同一无标号图。

消去星的叶子，中心的 Schur 补为 `(49−p)/7>0`。其余独立边块特征值为 6、8。于是 A 正定，记 `a=7+p3−p5`，可得

* `B=4+1ᵀA⁻¹1=4+(p+u)/7+a²/[7(49−p)]+m3/3+m5/4`。
* `det(G)/4^28=det(A) B=7^(p+u−1)(49−p)48^(m3+m5) B`。

任一可行符号列 v 都满足 `vᵀG⁻¹v=1`，即 `(Q−4)B=W²`，其中 `Q=vᵀA⁻¹v`、`W=1ᵀA⁻¹v`。整体反号使中心为正一。星的两组叶子及孤立点符号和分别为 x、y、s，令 z=7+x−y。它们连同中心对 Q 的贡献为 `(p+u)/7+z²/[7(49−p)]`，对 W 的贡献为 `(x+y+s)/7+az/[7(49−p)]`。在边权 e 的 m 对中若有 h 对同号，两端总和为 t，则再加 `2h/(7+e)+2(m−h)/(7−e)` 和 `t/(7+e)`。程序逐个试 h 及 t，清分母后求整数平方根，两种符号都反推 s。

每种列型提供向量 `(1,x,y,s,t3,t5)` 的外积下三角及两个 h。实际列相加必得到相应类矩形块上的 Gram 元素和，以及 `13m3,17m5`，后两项来自每对的同号次数。只要该目标不属于允许列型在模 31 下的线性张成就能排除。

175 个非空特殊边签名产生 44 个平方排列，其中 7 个低于记录、11 个位于上述半开区间、26 个更高。11 个区间内排列均由空列型或模 31 张成排除。把范围扩大到全部 37 个不低于记录的排列，9 个无列型，27 个不在张成内。余下的 `(c3,c5,p3,p5)=(14,0,14,0)` 为纯星，`k=4747561509943` 严格超纪录，删中心得到 28 阶非对角恒一块。这最后一步需单独援引基线 [Exact.Panel.excludes](https://github.com/u5n/maxdet-27-29/blob/a3f20f3894d70b7e2d891f12c4db428635447a51/supplements/Closure/Panel.lean#L285)，脚本仅报告适用情形。无特殊边时归一化平方为 `57·7^28`，不是完全平方。整个讨论都局限于给定图类与迹阈值。
