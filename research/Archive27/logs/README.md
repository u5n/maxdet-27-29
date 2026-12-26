# 核验记录

[evidence.csv](evidence.csv) 按模块记录本目录 124 份 Lean 源码的 SHA-256、
严格编译与另起进程重放所用日志。编译列覆盖 124 份。重放列留空表示
尚无该模块的单独重放记录。当前有 68 份重放通过，覆盖 Kernel 和
Data.P000 至 P066。编译本身包含 Lean 内核的常规检查。重放再次调用同一
版本的 Lean 内核，并不构成独立内核实现。

## 严格编译

- [build.log](build.log) 保存归档数据库、通用判据和归档定理的命令、
  时间、内存和公理输出。数据模块有 81 个，统一通过 `Archive27.Database` 导入。
- [build-extras.log](build-extras.log) 是后续结构证明的逐模块复验，到
  `Archive27.Blocks` 为止。已完成的 11 个模块各有退出码。资源调度暂停了
  后续复验，因此末尾没有整组完成标记。
- [original-build27.log](original-build27.log) 收集其余模块原先逐文件的
  严格编译输出。`lean -j1 -DwarningAsError=true` 和关闭异步详析的
  `lean -j1 -DElab.async=false -DwarningAsError=true` 都将警告视为错误。
  原编译的完成时间取自对象文件，源码与对象的哈希为事后补录。
- [seed-build.log](seed-build.log) 保留原始种子模块的编译输出。曾调整
  文件头注释，现已还原为编译时的源码。[examples.log](examples.log)
  复核了 `Seed.lean`、`Paths.lean` 与 95 步共享路径的完全一致性。

## 重放与外部检查

[replay-data.log](replay-data.log) 使用
[Closure/check.py](../../../supplements/Closure/check.py) 的
`LeanChecker.replayFromImports`。最后一个开始标记属于 P037，
后续从该模块重新开始。[replay-batches.log](replay-batches.log)
改用 [replay_batch.py](../../replay_batch.py) 将依赖放入共享环境后
按顺序调用 `Kernel.Environment.replay`，仅计入有通过标记的模块。

[verify.log](verify.log) 和 [roundtrip.log](roundtrip.log) 记录对压缩输入、
矩阵描述、行列式标签和生成文件的外部交叉检查。
入口命令与这些检查能支持的结论见[上级说明](../README.md)。
