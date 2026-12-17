[← Back](../README-zh-hans.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 官方 ω-Y 的序型

本目录比较官方 ω-Y 序列的序型 $`|\text{official ω-Y}|`$ 与 weak magma ω-Y 序列的序型 $`|\text{weak ω-Y}|`$。后者由 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 在 Lean 中求得。目标是

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 现状

- 纸面证明：已完成。工作笔记在 [notes/](notes/)（仅日语）。证明链的概览见 [notes/24-status.md](notes/24-status.md)，其复查见 [notes/40-review.md](notes/40-review.md)。
- Lean 中已证明：$`|\text{official ω-Y}| \le |\text{weak ω-Y}|`$（[WyPto/Total/Dynamics.lean](WyPto/Total/Dynamics.lean) 中的 `WyPto.Dyn.omegaType_le_weak`）。
- Lean 中的等式：[WyPto/Cmp/RmkCells.lean](WyPto/Cmp/RmkCells.lean) 中的 `WyPto.Cmp.omegaType_eq_weak_of_Cells_TR` 由以下两个假设推出等式。两者都已在纸面上证明，但尚未在 Lean 中证明：
  - `HypRmkCells`：在每个复制的列上，weak 规则与 marker 规则放置相同的节点（[notes/12-leaves.md](notes/12-leaves.md) 的命题 10.27；计划见 [notes/44-rmk-lean.md](notes/44-rmk-lean.md)）。
  - `HypTRw`：框架 $`W_k`$ 的性质 (TR⁺)（命题 10.68；计划见 [notes/41-lean.md](notes/41-lean.md) §7）。
- 以上每个定理只依赖公理 `propext`、`Classical.choice` 和 `Quot.sound`。

## 结构

- [WyPto/](WyPto/)：Lean 源代码。[WyPto/Official/](WyPto/Official/) 是官方展开，复制自 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)。
- [notes/](notes/)：工作笔记（仅日语）。

## 构建

在本目录中运行 `lake build`。工具链见 [lean-toolchain](lean-toolchain)。本项目通过 Lake 依赖 Mathlib 和 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)。

## 许可

Apache-2.0（[LICENSE](LICENSE)）。复制和改编的代码的声明见 [NOTICE](NOTICE) 和 [THIRDPARTY-zh-hans.md](../THIRDPARTY-zh-hans.md)。
