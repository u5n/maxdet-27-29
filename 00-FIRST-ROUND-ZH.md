# 27、29 阶最大行列式 · Lean 研究交付

**截至本次交付，两阶的无条件全局最优性均未在 Lean 中闭合。**
原仓库的 [论文](paper/main.pdf) 给出数学论证与外部程序相结合的精确结论。这里补了多条无需假定原始枚举完备性的 Lean 定理，另有严格限域的完整分类。请先查 [总审计日志](research/logs/full.log) 和 [构建方法](research/README.md)，再按需查证书。顶层原始 README、论文及历史声明保留原文。

令 $X$ 为 $n$ 阶符号阵，$g(n)=\max_X|\det X|/2^{n-1}$。两个原始见证均在 Lean 中验过。表中的上界不要求外部档案覆盖。

| 阶数 | 已达到的下界 | 上游矩阵补充包的 Lean 上界 | 本轮的 Lean 上界 | 与下界仍差 |
|---:|---:|---:|---:|---:|
| 27 | 198,087,192,576 | 252,500,463,604 | 203,133,168,717 | 5,045,976,141 |
| 29 | 4,429,211,904,320 | 5,046,634,155,845 | 4,747,561,509,942 | 318,349,605,622 |

与[上游 Lean 接口](research/logs/controls.log)相比，两段未决整数区间分别缩短约 91% 和 48%。这两项只量度区间长度，不能据此估计剩余证明工作量。29 阶历史文献中已有普通计算机辅助的更强严格上界 $329\cdot7^{12}$。本次 Lean 的严格界是 $343\cdot7^{12}=7^{15}$，价值在于从任意符号阵一直证明到叶子封闭，生成覆盖已在这个阈值完整接通。参看[文献核查](research/literature/AUDIT_zh.md)。

## 最先复核的四个结论

### 1. 27 阶归档已完全分类，生成覆盖仍缺

[Archive27.classify](research/Archive27/Main.lean) 对 3,868 个带编号输入逐项证明。能写成符号阵 $XX^{\mathsf T}$ 的恰为零基编号 2761。其余每个输入都可单侧排除。独立外部复核还给出 [99 个编号](research/Order27/deeper/repetitions.tsv) 到更早编号的同步置换，因而不能把 3,868 个输入理解成 3,868 个不同的同构类。

[Order27](research/Order27/README.md) 给出记录阈值处的新限制。对角为 27、非对角为 $-1\bmod4$ 的高值正定松弛矩阵，非对角只允许 $-5,-1,3,7$，其中 $-5$ 或 $7$ 合计至多出现于一个无序指标对。原论文上限为两对。已规范化的符号阵达到记录时，只要任一侧 Gram 删去一个指标后化为若干不交团，就必取记录等号，且两侧均为 $6+7+7+7$ 的标准 Gram。所称团以非对角 3 为边，其余非对角取 $-1$。还形式化了 $4h+3$ 阶的满阶松弛等号条件、低于 511 阶的有理分解严格性及第一至第三删除层的相关极值。详见上述专页的定理假设。

### 2. 29 阶百万输入已核对，量词方向不可交换

对规范化的 $X$，令 $A=XX^{\mathsf T}-28I$、$B=X^{\mathsf T}X-28I$。记 $a,b$ 为二者各自最大相同列重数。规范化指每行、每列的元素乘积都为 $+1$。转置后总能约定 $a\le b$。

[Catalogue29.archive_rejected](research/Catalogue29/Archive.lean) 在这个方向上只需**行侧**归档成员关系即排除。若两侧都在表中，必可选取上述方向，因而 [no_pair](research/Catalogue29/Archive.lean) 不需另加方向假设。不能据此断言单独拿出的任意一个表中 Gram 均无符号分解。共 1,062,989 条，另以显式标签和置换 [逐项核对](research/logs/verify-rows.log) 原始文件中的 431,573,534 个下三角元素。

[Upper29.global](research/Upper29/Result.lean) 使用独立的 125 页生成证书。第 28 层 696 个节点，最终 37 个平方叶，其中 21 个用 27 元面板排除，16 个由模 2 配对检验排除。全部 144 个 Upper29 模块另做过内核重放。原 C++ 搜索同阈值输出 29 个输入，[8 个差异](research/pilot/README.md) 已由局部符号和置换核清。Lean 直接处理 37 个叶子，不借用上述外部对照。

### 3. 29 阶移位秩至多三的精确最大值已在 Lean 闭合

[Tetra.three_sharp](research/Tetra/Sharp.lean) 对任意 29 阶符号阵给出

$$
\max_{\operatorname{rank}_{\mathbb Q}(XX^{\mathsf T}-28I)\le3}
 |\det X|=2^{28}\cdot315\cdot7^{12}
 =1,170,380,056,049,630,576,640.
$$

不需要规范化、归档成员或外部计算假设。达到等号时秩恰为三，行与列两侧各有至少 26 个指标，两两内积的绝对值等于 1。证明将[谱方差预算](research/Energy/Result.lean)、[整系数分解和 753 组有限整数矩](research/Trine/README.md)接到面板极值。

[秩至多四的延伸](research/Tetra/README.md) 有同一最大值。这个更强结论依赖外部精确生成。Lean 已证明给定 67 型、共 4,489 个有向组合的符号阵可实现性当且仅当为 $(10,24),(21,24)$ 或其逆序，还能恢复一个 28 阶 Hadamard 矩阵和三列标记。要把秩四结论变成完整 Lean，剩下的是 `Tetra.Coverage`，即证明满足阈值与秩条件的规范化 Gram 必被这 67 型覆盖。

### 4. 29 阶 Solomon 阈值的结构与双侧重数

规范化符号阵达到 $R=2^{28}\cdot320\cdot7^{12}$ 时，若 $A$ 或 $B$ 至多有六种不同的行，[Six29.precise](research/Six29/Result.lean) 已在 Lean 中判定必为记录等号、两侧均为 Solomon 的 $18,4,3,3,1$ 型，且各块的和也固定。此结论不需 67 型覆盖。另有 [普通面板上限 25](research/Panel26/Result.lean)、[删一坐标后正交上限 24](research/Panel25/Limit.lean)。

[Joint.universal](research/Joint/Universal.lean) **已在 Lean 无外部前提证明** $a+b\le40$。和为 40 时两侧均介于 18 和 22 之间。和至少 35 时移位秩至多 6，至少 38 时至多 5。达到记录且和至少 35 时，归一化行列式必为 $q\cdot7^{12}$，其中 $320\le q<343$ 且 $q$ 为整数。

进一步的[单侧多数类论证](research/Joint/Majority/README.md)配合外部精确计算得到**尖锐界 $a+b\le36$**。和至少 35 已迫使 $a=b=18$、两侧均为 Solomon 型且行列式取记录。更一般地，只需移位秩至多 6 且任一侧重数至少 15 即有同一结论。由此，严格改进者必须满足 $a+b\le34$。若其移位秩至多 6，则 $a,b$ 均至多 14。

这一步不依赖百万归档。外部生成 1,657 个压缩候选，其中 461 个由六类定理涵盖。其余 1,196 个用单侧逆二次型排除，53 个没有可行列和向量，1,142 个用模 31 分离，最后 1 个所需总分为 $-234$，但 74 个可行向量的分数均非负。另写的[核对程序](research/Joint/check_separators.py)改用有理消元和 29 阶逆矩阵恒等式，枚举全部坐标，复核重数 15 及 18 的两个证书表。两个表格合计 12,583,248 个格点，有重叠。[Joint.sharp_if_empty](research/Joint/Sum.lean) 在 Lean 中还需要一个单侧空集前提，故不能将尖锐界 36 算作无条件 Lean 定理。

## 其它已完成的独立研究

| 范围 | 结果 | 证据级别 |
|---|---|---|
| [27 阶删除层](research/Order27/deeper/README.md) | 第四至第六层松弛的精确极值与唯一结构，符号阵上界降至 $201180868465$，记录阈值处任一侧至多两次删除成团即强迫两侧标准型 | 数学证明和外部精确计算 |
| [27 阶诱导路径](research/Order27/deeper/COGRAPHS.md) | 若任一侧 Gram 的 3-边图没有诱导 $P_4$，达到记录即强迫两侧标准型。严格改进必须两侧各有诱导 $P_4$ | 外部余图枚举，564 个平方表示另作反向检查 |
| [27 阶标准型](research/Archive27/README.md) | 指定规范形的六阶角阵有 17 类，行列和多重集有序对 31 种，允许交换为 21 种 | Lean。分类对象是指定不变量 |
| [29 阶固定 Solomon Gram](research/Archive29/Census/README.md) | 4,918 个 H 类，2,627 个 HT 类，336 个自对偶 H 类。与 Brent 既有目录数目吻合 | Lean 证明结构，两个外部程序独立穷举类数 |
| [低秩等号标记分类](research/Tetra/independent/Marked/README.md) | 819,510 个 HT 类，1,639,020 个 H 类，可双向查表 | 外部精确计算，使用已知 28 阶 487 类分类 |
| [低秩等号距离](research/Tetra/independent/Marked/Distance.md) | 固定两侧带标号 Gram、全体行列乘积为正时，两组类型中不同 H 类或 HT 类的最小 Hamming 距离均为 32 | 初等论证和显式见证，另附外部全图核验 |

H 允许独立行列置换与变号，HT 再允许转置。两个 Gram 类型、行列和、距离图和符号阵等价类分别是不同的计数对象。

## 总目标还差什么

[总审计](research/audit/Full.lean) 对两个主声明的**完整类型**逐项做定义相等检查，再打开全部前提检查结论体。实际输出如下。

~~~text
Order27.optimal_if_empty target=27 optimalType=false standardAxioms=true binders=1 bodyOptimal=true
Order29.optimal_if_empty target=29 optimalType=false standardAxioms=true binders=1 bodyOptimal=true
~~~

这两个声明各有一个真正的数学前提。[常规验证](research/logs/full-regular.log)成功返回 0，额外的 `--require-optimal` 门槛按预期返回 1。不能以只使用标准公理或源码没有证明占位符为由，将条件定理当成全局闭合。

- **27 阶**的 [Residual](research/Order27/Residual.lean) 要排除一个规范化严格改进者。两侧都在档案外，都不能一次删除成团，各自满足候选、局部安全、配对及上述例外边约束。全局最优与此残余集为空等价。即使证明最优，等号分类仍需将达到记录的矩阵连到标准模型。
- **29 阶**的 [Residual](research/Order29/Residual.lean) 要排除一个取向满足 $a\le b$ 的规范化严格改进者。其行侧在档案外，两侧均至少七种不同移位行，且满足双侧配对与面板限制。归一化行列式位于 $(320\cdot7^{12},343\cdot7^{12})$。没有附加假设时，不能把整个区间直接改成 22 个整数倍。

## 建议优先顺序

1. 先将 67 型覆盖接到秩四定理。现有证明已含完整有限配对、实矩阵接口及见证，生成器有两条不同扫描路径供复核。规模小于百万档案。
2. 27 阶以非标准图必出现的诱导 $P_4$ 作固定起点，配合唯一异常边、平方性和前缀 Schur 界，再对接现成的单侧归档排除。不要直接假定正定松弛至多删除八点，已有删除距离十且高于记录的非平方反例。
3. 29 阶优先做带明确目标值的双点终端证书与可验证对称归约。[试验记录](research/pilot/README.md)中，原 C++ 最后一层的候选轮廓对数在 343、336、329 三个乘子分别为 3,074、417,008、66,017,760。仅看最终目录行数会严重低估生成覆盖成本。若先解决整除推论，[Joint.nondivisible_iff](research/Joint/Divisibility.lean) 已在 Lean 中证明，现有严格界下只要针对 $46,47,48$ 三个 $7^{13}$ 倍数分别证明其不能成为最大值，即可证明最大值不被 $7^{13}$ 整除。单靠这一步不能断定 7 进赋值恰为 12。

## 如何验收

1. 解压后进入 `maxdet-27-29`。先核对交付文件和上游 Git 对象，无需网络或 Lean。

   ~~~sh
   python3 -B research/package.py
   python3 -B source-record/verify.py
   python3 -B research/audit/check_logs.py
   python3 -B research/check.py --audit --list
   ~~~

2. 安装 elan 与 Python 3.11 或更高版本，按[验证指南](research/README.md)联网获取锁定的依赖。矩阵工程从 `supplements/MaxDetLean` 选择 Lean 4.36.0，Mathlib 锁定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。原仓库顶层的 4.37.1 算术工程单独保留，本轮未重编该工程。全量验证可在仓库根目录执行以下命令。

   ~~~sh
   bash research/verify.sh
   ~~~

3. 本轮逐批严格编译了 [945 个矩阵模块](research/logs/all-modules.log)，包括上游 32 个模块和本轮新增的 913 个模块。[最后的总审计](research/logs/full.log) 在同一环境中导入整个集合，打印 50 条重点声明的公理依赖。另有[对象交叉检查](research/logs/objects.log)核对 47,492 项导出依赖，所有记录均只使用标准三公理的子集，50 条重点输出逐一一致。8 个编译器生成的私有辅助常量没有独立导出条目。二进制元数据读取只作核对，不能代替内核。
4. [内核重放清单](research/logs/replay-index.log) 只计带有当前源码哈希的额外重放成功行，计入 654 个模块。Order27 的 219 个、Upper29 的 144 个、Tetra 的 6 个和 Joint 的 4 个均已完成二次重放。历史 `Closure.Final` 单独重放被信号 9 终止。构建日志中保留早期失败与后续成功的记录。本轮按模块分批构建，再统一审计，没有从空目录连续重建第二遍。
5. [源流记录](source-record/README.md) 包含只读基线、Git 全树核对、下载摘要和改动说明。84 个原始 Git 文件逐字节保留。上游 `Wide27` 原版超过本机可用资源，核验工程只对两个证明分别分成 8 片和 32 片，保留[差异](research/adapted/Wide27.diff)和[输入及结论对照](research/adapted/verify.py)。本轮新工作在 `research/`，没有推送 GitHub。压缩包不含可重建的 Mathlib、编译器和编译产物。

[改动清单](research/CHANGES.md)列出 945 个模块的分组及核验进度。[英文交接](research/HANDOFF.md)按后续目标列出接口，[阶段记录](research/STATUS.md)保留真实时序、历史限制与验证边界。原预印本、归档、先前已知构造和外部分类的归属见各专题说明及[文献复核](research/literature/AUDIT_zh.md)。本次没有据检索未命中断言优先权。
