# 27 阶全局覆盖的证明路线

令 \(R=198087192576\)，\(A=2^{26}R\)，\(T=(A-1)^2\)。矩阵阶数始终是 27。以下代码使用未经缩放的行列式。对整数符号矩阵的 Gram 而言，严格超过 \(T\) 等价于原符号矩阵行列式的绝对值至少为 \(A\)。这样同一条路径也能处理取等情形。

## 从全体候选到最后两个坐标

1. 沿用上游 \(\mathrm{Exact.coverage}\)。在原 Gram 里选一个行列式最大的 25 阶主子矩阵，然后向下每次删去一个坐标使新主子式最大。反向的合法一步从 \(P\) 增到 \(Q\)，记 \(r=|P|\)、\(D=\det P\)、\(E=\det Q\)。需有 \(TD^{26-r}<E^{27-r}\)，且删去新增坐标达到 \(Q\) 的最大单删主子式。
2. [Limits.lean](Limits.lean) 从上一轮证明取得字母表 \(-1,3,-5,7\) 以及至多一对异常位置。这些是高行列式的推论。它们与生成的档案是否完备无关。
3. [Steps.lean](Steps.lean) 和 [Walk.lean](Walk.lean) 在整数上推进加边框的行列式和伴随矩阵。若 \(K=\operatorname{adj}(P)\)，一个新列 \(x\) 的值为 \(E=27D-x^TKx\)。在写完前 \(i\) 个坐标后，\(E_i/D_i\ge E/D\)。因此部分列也能按同一阈值剪枝。最大单删条件逐位置化为 \(K_{jj} E+(Kx)_j^2\le D^2\)。
4. [Sort.lean](Sort.lean) 证明可以在每个允许换位的类内排序。换位只须在这两个位置之外保持相同的行，因此非邻接的同邻域点也能一起处理。[Order.lean](Order.lean) 验证后续重排的安全性。着色碰撞最多令工作量增加。合并状态时比较完整的矩阵。
5. [Complete.lean](Complete.lean) 的 `complete` 和 `both` 在原阈值无条件证明候选落入明确定义的有限生成结果。这里的列表是递归计算式。这条定理没有把列表直接等同于历史文件。全局证明还要核对所有生成结果。

## 末两列的有理型与算术检查

[Witt.lean](Witt.lean) 抽取四值不变量所需的二元关系。[Odd.lean](Odd.lean) 处理奇素数，[Two.lean](Two.lean) 处理 2。到 47 的 15 个参数见 [Primes.lean](Primes.lean)。奇素数的剩余类表和二进制情形的有限枚举都由内核检查。

若前导主子式依次是 \(D_0=1,D_1,\ldots,D_{25}=D\)，每个主元的平方类由 \(D_{i-1}D_i\) 表示。设第一列给出 26 阶值 \(E\)。完整 Gram 行列式是平方，故最后两个主元的平方类是 \(DE\) 及 \(E\)。[Before.lean](Before.lean) 证明该条件在配对前就能逐列使用，而且反转最后两列也成立。[Preflight.lean](Preflight.lean) 更早在 25 阶检查某个素位的所有局部平方类。如果 2 处八类或任一奇素位四类全部失败，可以直接拒绝整个矩阵而不生成任何列。[Prune.lean](Prune.lean) 将该判据接到分支证明。

主列取两张 26 阶面中较大的一张，另一张记作 \(F\)。根据 \(E^2>TD\) 先搜主列，再用已搜到的最大值 \(E_{\max}\) 和 \(F E_{\max}>TD\) 搜副列。两列各自排序时允许的相对位置不同。[Restore.lean](Restore.lean) 由各换位类的配额恢复位置，只在主列的稳定子下再次排序。两个面相等时保留两种方向。

设 \(u=Kx\)，\(y'\) 是某次换位恢复，\(t\) 是最后两点间的条目。由凝聚公式得到
\[
 D\det G=EF-Z^2,\qquad Z=Dt-u^Ty'.
\]
[Spacing.lean](Spacing.lean) 与 [Period.lean](Period.lean) 证明所有这些 \(Z\) 都在同一整数格点列中。其步长是 \(4D\) 和同一换位类内所有 \(4(u_i-u_j)\) 的最大公约数。设步长为 \(m\)，普通情形 \(4D/m\mid42\)，允许一个异常对时 \(4D/m\mid840\)。[Interval.lean](Interval.lean) 先在 \(Z^2<EF-DT\) 限定的区间筛选可能的平方，再尝试恢复。[Sieve.lean](Sieve.lean) 证明不会漏掉合法配对。

## 逐层证书

[Box.lean](Box.lean) 用两个自然数存放字母表矩阵和整数证书。后者有 \(2r\) 行，前半为逐行消元向量，后半宣称是伴随矩阵。用带符号的基数多项式卷积一次读取多行点积。[Validate.lean](Validate.lean) 由对角与三角条件恢复全部前导行列式，并由乘积等式确认伴随矩阵。证书可以来自不受信的程序。

[Pass.lean](Pass.lean) 的 `Transfer` 表示从已覆盖的上一层到下一层的一步覆盖。检查每个父标签、所有符合门槛的新列、每个子标签全部条目及绑定到新标签的置换。[Stream.lean](Stream.lean)、[FastLink.lean](FastLink.lean)、[Rapid.lean](Rapid.lean) 提供同一命题的不同实现。后者把换位检验化成两个六位字行的按位异或。上游不要求认可任何外部散列或图同构结果。

[Branches.lean](Branches.lean) 的 `Active` 表示从此处能继续到合法的 25 阶末端。`Solved r L` 表示从这一层的每个活跃标签出发，原 Gram 都能归到历史档案。它允许在不同深度分支、拼接和复用结果。[Tickets.lean](Tickets.lean) 的一个末端证书只提供上述矩阵字和第一列阈值。列、配对和终端判据由检查器计算。主行列式阈值一直包含等号，故 `solved_optimal` 与 `solved_rigidity` 共享同一个有限检查目标。

## 来源

推导起点是 [上游论文第 4 节与第 5 节](../../maxdet.tex)、[上游 Exact.Search](../../supplements/MaxDetLean/Exact/Search.lean)、[上游树程序](../../tree.cpp) 以及上一轮的 [Order27](../Order27/HANDOFF.md) 和 [Archive27](../Archive27/README.md)。本目录中关于换位、打包乘法、额外格点筛和分支组合的证明随源码提供。外部比较程序保留对输入源内容的哈希记录。
