# 核验记录

[evidence.csv](evidence.csv) 列出 57 份 Lean 源码的 SHA-256、严格编译
日志，以及另起进程重放的记录。编译列覆盖全部 57 份，前 50 份另有
[replay.log](replay.log)。重放列为空表示尚无该模块的单独重放记录。
两次检查都使用 Lean 4.36.0 的内核。

跨目录的工作时段和证据边界见 [independent.md](independent.md)。

## 编译与重放

- [build.log](build.log) 和 [extra-build.log](extra-build.log) 记录
  1,994 行归档排除的 50 个模块。前者逐页构造 1,988 行，后者补入四个
  非负分离式和两个模 31 分离式。重放通过
  [Closure/check.py](../../../supplements/Closure/check.py) 对每个模块
  单独调用 `LeanChecker.replayFromImports`。
- [original-build29.log](original-build29.log) 保存五类归约和 Solomon
  结构的六个模块逐文件编译输出。原编译使用
  `lean -j1 -DwarningAsError=true`。完成时间取自对象文件，源码与对象的
  哈希为事后补录。
- [structure-build.log](structure-build.log) 对应
  [Census/Structure.lean](../Census/Structure.lean)。为减轻重复导入，
  七个主题合并为一份源码，编译时的文件名是 `Tot.lean`。交付内容与通过
  `lean -j1 -DElab.async=false -DwarningAsError=true Tot.lean` 的内容
  逐字节相同。该命令未保存对象文件。
- [structure-named-build.log](structure-named-build.log) 于 2026-12-26
  00:37:31 UTC 完成同一源码的正式模块编译，生成
  `Archive29.Census.Structure` 对象，打印 11 项公理依赖与源码和对象摘要。
  该模块本轮未单独重放。
- [six-gen.log](six-gen.log)、[six-build-base.log](six-build-base.log)、
  [six-build.log](six-build.log) 和 [six-replay.log](six-replay.log)
  是另一个目录 [Six29](../../Six29/) 中 41 个终端的辅助记录。
  这些模块未计入本目录的 57 份源码。

## 外部检查

[roundtrip.log](roundtrip.log) 和 [verify.log](verify.log) 记录压缩输入与
Lean 数据字面量之间的核对。[census-switch.log](census-switch.log) 记录
两种固定 Gram 完全枚举程序的逐字节比对。[packed-external.log](packed-external.log)
另行核对代表、区分码与对称细分。这些程序是外部计算。有关覆盖范围与复算命令，
见[上级说明](../README.md)和 [Census](../Census/README.md)。
