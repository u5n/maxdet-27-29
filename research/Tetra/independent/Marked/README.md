# 29 阶低秩等号矩阵的等价类与逐类可复原目录

## 结果与证据级别

在[上级证明第 6 节](../../README.md)的双射和 28 阶 Hadamard 矩阵 487 类定理下，统计 29 阶符号矩阵 $X$ 满足

$$
\operatorname{rank}(XX^\mathsf T-28I)\le4,\qquad
|\det X|=2^{28}\cdot315\cdot7^{12}.
$$

允许行列置换和行列变号的等价记为 H，再允许转置记为 HT。29 阶的两类有序 Gram 对按照[上级编号](../../README.md)只保留列侧为 24 的朝向。

| 情形 | 28 阶矩阵上的无序标记 | 28 阶有标记的 H 类 | 29 阶 HT 类 | 29 阶 H 类 |
|---|---:|---:|---:|---:|
| $(10,24)$ | 1,410,729 | 771,410 | 771,410 | 1,542,820 |
| $(21,24)$ | 94,587 | 48,100 | 48,100 | 96,200 |
| 两者合计 | 1,505,316 | 819,510 | **819,510** | **1,639,020** |
| 不可用的三列标记 | 90,096 | 48,627 | 无 | 无 |

每个可用的标记构造移位秩恰为三的矩阵。29 阶列侧的三个移位等类对比行侧的四个等类，使两个转置朝向永不 H 等价。分类同时给出了 HT 类的代表矩阵索引。只需不到 1 MiB 的数据表，即可任选其中一个恢复。

这是**外部精确计算**。它没有被编译成 Lean 证明，不代表对所有 29 阶符号矩阵的最优性判断。关于 28 阶基底的完备性依赖已有的分类定理。即使只把 487 个基底当作给定的输入，以下双向检查也直接给出这些基底产生的互异标记数，无须引用完备性。对历史首创性不作判断。

## 复核与导出

在仓库根目录执行。需要 Python 3.11 以上和 C++20 编译器。可选的 `--sanitize` 打开未定义行为检查，打包前使用了该选项。全程不联网。

~~~sh
bash research/Tetra/independent/Marked/verify.sh --sanitize
bash research/Tetra/independent/Marked/all.sh
python3 -B research/Tetra/independent/Marked/representative.py 0
python3 -B research/Tetra/independent/Marked/representative.py 819509 --transpose
~~~

[verify.log](verify.log) 记录检查结果与相关文件的 SHA-256。导出时请给出 0 至 819509 的 HT 序号。默认列侧为类型 24，加 `--transpose` 得配对的另一 H 类。导出器检查全部列对内积和行型、行列乘积，并执行 29 阶 Bareiss 整数消元。日志中的边界抽查选择了每个有标记基底的首尾代表，去重后共 973 个。[all.cpp](all.cpp) 另行构造全部 819,510 个代表。它逐一检查行列乘积、全部行对和列对的内积、四类行型。列侧各类分别有 $22,4,3$ 列，由 Sylvester 恒等式有
$$
\det(X^\mathsf T X)=28^{26}
\det\begin{pmatrix}
50&4&3\\
22&32&15\\
22&20&31
\end{pmatrix}
=28^{26}\cdot32400.
$$
这一步对所有代表直接核对 Gram 结构，以同一个三阶公式证实行列式，详见 [all.log](all.log)。

- [columns.txt](columns.txt) 每行是一个 28 阶基底的 28 个十进制列掩码。第 $r$ 个二进制位为 1 表示第 $r$ 行为负，$r$ 从零开始。
- [leaders.txt](leaders.txt) 每行有 819 个十六进制数字。按无序三列的零基字典序共有 $\binom{28}3=3276$ 位，最低位对应 $(0,1,2)$。各可用轨道仅其字典序最小的三列位置为 1。跨基底先按行号排序，再按三列位置排序，即为 [representative.py](representative.py) 所用的序号。
- [orbits.txt](orbits.txt) 各行依次列出基底零基行号、搜索节点数、送入符号提升的置换数、提升成功数，随后按不可用标记、类型 10、类型 21 各列出原始标记数和轨道数。

## 从给定矩阵反查等价类

[locate.py](locate.py) 接受 29 行、每行 29 个 `+` 或 `-` 号的文件或标准输入。允许以 `#` 开头的注释行。它先将行列乘积规范化，辨认转置方向、特殊行和三块列，然后恢复一个 28 阶有标记基底。图不变量的 SHA-256 索引 [index.txt](index.txt) 只用于加快查找。程序最后构造带符号置换，逐项核验 841 个原始矩阵条目。任一散列值都不会单独作为等价依据。

~~~sh
python3 -B research/Tetra/independent/Marked/locate.py matrix.txt
python3 -B research/Tetra/independent/Marked/locate.py --examples
bash research/Tetra/independent/Marked/lookup.sh
~~~

输出给出 HT 序号、朝向、原矩阵的行列符号及新的行列下标。记导出的默认朝向代表为 $U$，输入为 $A$，输出的两组符号为 $s,t$，行列像为 $p,q$，全部下标从零开始。若 `transpose` 为假，则 $s_i t_j A_{ij}=U_{p_i,q_j}$，若为真，则 $s_i t_j A_{ij}=U_{p_j,q_i}$。

| 输入 | HT 序号 | 基底行号 | 标记 | 默认朝向的 Gram 类型 |
|---|---:|---:|---|---|
| [Williamson 例](../../witnesses.py) | 560335 | 307 | $(0,3,7)$ | $(10,24)$ |
| [Paley 例](../../witnesses.py) | 704641 | 430 | $(0,1,2)$ | $(21,24)$ |
| [26 面板 Lean 见证](../../../Panel26/Hull/Attain.lean) | 704641 | 430 | $(0,1,2)$ | $(21,24)$ |

后两者实际属于同一 H 类。具体逐项等价见证见 [locate.log](locate.log)。反查脚本会另外从每个基底取字典序最后一个代表，在换序、变号、转置后再反查，用以核对序号和朝向。

## 28 阶输入来源

2026-12-25 UTC 查阅 Brendan McKay 的 [Hadamard 数据页面](https://users.cecs.anu.edu.au/~bdm/data/hadamard.html)与 [28 阶文件](https://users.cecs.anu.edu.au/~bdm/data/hadamard/had28.txt)。[catalogue.py](catalogue.py) 根据源文件逐行的 28 个十六进制行字，将首行、首列定向为正，再排列行和列，并存为负号列掩码。所附数据是上述重编码。规范化空白时各行字段间用单空格，各行末尾用 LF，得到的源数据 SHA-256 为 `7a3b65e797cf9248b11407f38f82fdbbf20b4689e20f73e0b4865855d6ce7562`。若已有本地副本，可另执行

~~~sh
python3 -B research/Tetra/independent/Marked/catalogue.py --source /path/to/had28.txt
~~~

完备性采用 Kimura 的 28 阶分类和 E. Spence 的独立核验。Spence 的 [Classification of Hadamard matrices of order 24 and 28](https://doi.org/10.1016/0012-365X(93)E0169-5)，*Discrete Mathematics* **140** (1995), 185–243，表 1 和表后文字给出 487 个基底和 208,310 个非同构相应设计。这里另由行列对上的 Burnside 计数得到 208,310，该数只作交叉比对。关于三重规范化构造的历史背景见 Orrick 和 Solomon 的 [Large-determinant sign matrices of order 4k+1](https://arxiv.org/abs/math/0311292) 第 2–5 节。本目录在上级双射基础上枚举与验证标记轨道。

## 标记和定向

令 $H$ 是一个 28 阶 Hadamard 矩阵，选定三个不同列的无序集合 $M=\{i,j,k\}$。令

$$
f(i,j,k,l)=\sum_r H_{ri}H_{rj}H_{rk}H_{rl}.
$$

绝对值在行列置换和变号下不变。将每一行乘以该行三个标记项的积，标记项乘积即为正。此时其他列的列和为 $f(i,j,k,l)$。程序核验了全部 1,595,412 个原始标记。每个标记的 25 个外部列和之绝对值只能为下列两种多重集之一。

- 22 个 4 和 3 个 12，标记可用。
- 24 个 4 和 1 个 20，标记不可用。

这也由 Parseval 和每个四列相关值模长为 4、12 或 20 得到。将外部列统一定向至负和。在三个列和为 $-12$ 的重列上，正号集合两两交集大小为 1。三重交集大小为 0 时得到类型 10，为 1 时得到类型 21。构造时将标记三列的四种符号模式换成四列，唯一正号给出所属模式。再加上仅这四列为负的第 29 行。[上级证明](../../README.md)给出逆构造，从而标记 H 类与这些 29 阶 HT 类一一对应。

## 为何轨道总数是精确值

[mark.cpp](mark.cpp) 在每个基底上搜索列置换，始终维持四列相关绝对值和下述点、对不变量。固定部分置换时，选择像集最小的未定点作下一次分支，增量检查与已定点构成的四元组。每个完整置换还要通过符号提升。取同一个三元组，分别附上列 0 和列 $i$，比较对应两个相关值的符号改变量。它们均非零，故其比决定了第 $i$ 列相对第 0 列的翻转。将得到的列翻转用于置换后的矩阵，再逐行沿第 0 列定向，最后直接比较两边的行集合。成功的置换给出实际等价见证。对其在标记上的作用做并查集合并和不动点统计。

[replay.py](replay.py) 读取这 37,153 个列置换，用不同的符号提升检验。先将置换后的行在第 0 列定向，得到行集 $W$。原矩阵行集为 $R$。两者都含零掩码，故合法的列翻转掩码 $u$ 必须属于 $R$ 且满足 $W\oplus u=R$。遍历 28 个掩码，每次恰有一个解。随后用显式乘法验证各置换集的封闭性，提取生成元，按生成元遍历三列轨道，重建全部代表位图。也用循环分解为每个置换数出被它固定的三列，与轨道数核对。由此给出标记类数量的上界。

[separate.py](separate.py) 不读取任何置换列表，以不变量给出同样的下界。对每个无序对 $i,j$，以余下 26 点为顶点，$|f(i,j,k,l)|>4$ 时连边 $kl$。从每个顶点起算各层最短路距离的顶点数，将此序列编码成以 1 开头的 32 进制整数，每层计数至多 26，故无损。对这些整数排序得对标记。某列与全部列的对标记多重集给出点标记。全体点标记的多重集区分了 487 个基底。在每个基底内，对任一选中的三元组 $i,j,k$，逐点记录

1. 该点的点标记。
2. 该点到三元组各点的对标记多重集，自己到自己取保留值 0。
3. 该点与三元组的四列相关绝对值，在三元组上该值为 0。

这 28 个记录排序后，区分了该基底上的全部可用代表。Python 使用整数和元组的精确比较，无须任何关于随机散列碰撞的假设。C++ 也执行一个有压缩的不变量比较，不同压缩值足以排除等价。即使单独对搜索完备性存疑，上述显式等价与精确不变量已经从两端确定了可用标记的轨道数。

## 稳定子与有标号计数

[replay.py](replay.py) 还从上述精确分离独立核实每个列置换群的阶，连同不可用标记的轨道数。设已显式验证的群为 $U$，全部可提升的列置换组成 $G$。因已证明标记数相等，$G$ 保持每个可用标记的 $U$ 轨道。将这些轨道编号当成三元组的颜色，另将不可用标记合为一种颜色。

逐次固定点。对当前固定点集合 $S$，其逐点稳定群 $G_S$ 必须保持余下每个点的下列资料。它们分别为该点和各固定点共同参与的三元组颜色多重集、该点与每对固定点的三元组颜色，以及该点与每三个固定点的四列相关绝对值。也计入该点参与的所有可用三元组颜色多重集。若一个点所在的等资料格恰好与其 $U_S$ 轨道同大，便已确定其 $G_S$ 轨道大小。将此点加入 $S$，继续相同论证。

必要时再利用未固定点两两间的三元组颜色和四列相关作细分，按邻点所在格和边资料的多重集细化各格。若仍无进展，试把各候选点分别临时加入 $S$，按与固定点的四列相关给剩余顶点和边着色，迭代上述细化并比较规范排序后的全过程。所有用于细分的量在相应稳定群下均不变。程序对 487 个基底分别完成这条稳定子链，末端所有格都是单点。故各级轨道大小的乘积既是 $|U|$ 也是 $|G|$。这项检查不要求相信 C++ 程序的搜索树无漏项。

每个列置换若能提升，固定第 0 列的翻转后其余翻转及行置换都唯一。前者由四列相关非零，后者由不同行互不相反得到。因此列作用的核只有同时全体行列变号。对任一可用标记，设它的列置换稳定子阶为 $g$。此值也等于所得规范化 29 阶矩阵在行列置换下的稳定子阶。为见这一点，先将基底定向至三标记列乘积为正、其余列和为负。标记稳定子给出非标记列的置换与一个三标记坐标的带符号置换，后者符号积为正。它对四种乘积为正的符号模式的作用忠实，阶数 $3!\cdot4=24$，故给出全部四格置换。反过来，29 阶的置换自同构必保持唯一的特殊行及三块列，四列块的置换因此唯一恢复上述带符号置换。两个过程互逆。

| 稳定子阶 $g$ | 类型 10 的 HT 类 | 类型 21 的 HT 类 |
|---:|---:|---:|
| 1 | 769,900 | 47,472 |
| 2 | 1,188 | 428 |
| 3 | 280 | 172 |
| 4 | 16 | 24 |
| 6 | 18 | 0 |
| 9 | 6 | 4 |
| 18 | 2 | 0 |

两类合计有 817,372 个 HT 类的规范化矩阵具有平凡置换稳定子。记各行合计为 $n_g$。每个 HT 类有两个 H 朝向，故行列乘积均为正的**有标号**矩阵总数为

$$
2(29!)^2\sum_g \frac{n_g}{g}.
$$

每个规范化矩阵恰好对应 $2^{57}$ 个带标号符号矩阵，这是自由选择行列变号并除去同时全体变号的结果。在奇数阶中，规范化代表在变号轨道中唯一。两种整数计数的十进制展开见 [verify.log](verify.log)。

## 固定双 Gram 时的最短跨类距离

这里额外要求行列乘积皆为正，固定归一化后的**两个带标号 Gram 矩阵**，距离取不同符号项的个数。

[单秩改动定理](Rigidity.md) 给出一个不需枚举 28 阶矩阵的限制。若差矩阵秩为一并保持至少一个 Gram，则这次改动只能是某行或列变号、交换两行或两列、交换时同时将这两条线变号。若固定两个 Gram，就只能在同一移位等类内交换。每次交换改变 28 项。类型 10 和类型 21 的两类矩阵分别有 417 和 465 个这样的邻居。

[最短距离证明](Distance.md) 进一步给出两类中**不同 H 类之间的最小距离皆为 32**。要求不同 HT 类也得到同一最小值。任意距离 32 的改动，其支撑必为八个行对和八个列对一一匹配后的八个 $2\times2$ 方块。每块交换正负号前都是棋盘形，差矩阵秩为八。下界用两侧 Gram 的正交恒等式和四条线不可能逐项乘出常数的事实，两个上界见证都收在 [pairs.txt](pairs.txt)。只想验证上界可单独运行下面的第一条命令。

~~~sh
python3 -B research/Tetra/independent/Marked/pairs.py
bash research/Tetra/independent/Marked/distance.sh
~~~

[图的全部行](graph.txt)与[核验记录](distance.log)还列出全目录内所有距离 32 的改动。1,532 个 HT 类有此类邻居。程序在每个代表上逐项核验改动，共核验 21,504 次有向改动，检查双方 Gram、实际距离、同一代表各改动的差异与逆方向计数。将同类合并、去掉自环和重边后，得到 10,398 条跨类边，组成 16 个非平凡连通分量。其余 HT 类为孤立点。这一图的完整性需用到 28 阶分类与本目录的标记轨道计算。

## English handoff

The exact orbit calculation here pertains to the order-29 equality family with shifted Gram rank at most four. The [inverse construction](../../README.md) identifies its classes under signed row and column permutations and transpose with admissibly marked order-28 Hadamard matrices up to signed row and column permutations alone. This gives 771,410 HT classes for the pair of Gram types $(10,24)$ and 48,100 for $(21,24)$. The two orientations of each class are inequivalent without transpose. The total is 819,510 HT classes, or 1,639,020 H classes. The 487-class result of Kimura and Spence supplies completeness of the starting catalogue. This extension uses exact external programs and has no Lean coverage claim.

Run `bash research/Tetra/independent/Marked/verify.sh --sanitize` at repository root. There are two separate witnesses to the admissible orbit count. First, explicit permutations with signed lifts connect every marking to the representative stored in [leaders.txt](leaders.txt). Second, exact distance-shell invariants of the pair graphs distinguish all 487 bases and all selected markings within each base. A further orbit–stabilizer chain certifies the projected group orders independently of completeness of the C++ permutation search. The additional script `bash research/Tetra/independent/Marked/all.sh` checks both Grams of all 819,510 representatives. The Python checker also recovers the published count of 208,310 descendants by Burnside's lemma. Use `representative.py INDEX` to export an individual matrix, with zero-based index in 0 through 819509. Use `--transpose` for the partner orientation. For the inverse task, `locate.py MATRIX` recovers an index and validates the signed permutations against all 841 entries of the input. Run `bash research/Tetra/independent/Marked/lookup.sh` for the inverse tests. The data tables, source links, checksums, and verification logs permit offline reproduction.

With products normalized and both Grams fixed, [Rigidity.md](Rigidity.md) proves a rank-one restriction, and [Distance.md](Distance.md) proves that the shortest Hamming distance between different H classes is 32. The four explicit matrices in [pairs.txt](pairs.txt) realize the bound for both Gram pairs. The full graph verification command is `bash research/Tetra/independent/Marked/distance.sh`.
