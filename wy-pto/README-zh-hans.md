[← Back](../README-zh-hans.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 官方 ω-Y 的序型

本目录比较官方 ω-Y 序列的序型 $`|\text{official ω-Y}|`$ 与 weak magma ω-Y 序列的序型 $`|\text{weak ω-Y}|`$。后者由 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 在 Lean 中求得。我们在 Lean 中证明了以下等式。

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 现状

- 纸面证明：已完成。工作笔记在 [notes/](notes/)（仅日语）。证明链的概览见 [notes/24-status.md](notes/24-status.md)，其复查见 [notes/40-review.md](notes/40-review.md)。
- 已在 Lean 中无附加假设地证明[序型相等](WyPto/Transfer/Cofinality.lean)。 `WyPto.omegaType_eq_weak`
- 保持序列不变的映射给出了从 weak 到官方的共尾序嵌入。两族种子序列的秩也互相共尾。 `WyPto.weakEmbedding_cofinal`, `WyPto.seeds_mutually_cofinal`
- 已证明 [marker 规则与 weak 展开一致](notes/50-rmk-proof.md)。通过[细分边](notes/51-subdivision.md)证明了展开后父编号的一致性及 `HypRouteTotals`。
- 在[框架间的比较](notes/45-transfer-lean.md)中，已证明框架本身的父节点列号公式。展开后的公式已归约为[根的位置和累计个数](notes/46-frame-cuts.md)（`HypFrameCuts`）。 [`omegaType_eq_weak_of_cells_cuts`](WyPto/Transfer/FrameCuts.lean)
- 已对所有高度和列证明了[根的位置](notes/47-root-cases.md)。 [`LinkedFrames.root_cases`](WyPto/Transfer/RootCases.lean)
- 展开后的父节点编号序列相等，等价于[按父节点所在列统计的插入数相等](notes/48-parent-totals.md)。 [`hypExpandedParents_iff_totals`](WyPto/Transfer/RouteTotals.lean)
- 用 [weak 的标记表](notes/49-marker-bucket.md)替换 marker 的三项判定后，输出保持不变。
- 以上每个定理只依赖公理 `propext`、`Classical.choice` 和 `Quot.sound`。

## 结构

- [WyPto/](WyPto/)：Lean 源代码。[WyPto/Official/](WyPto/Official/) 是官方展开，复制自 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)。
- [notes/](notes/)：工作笔记（仅日语）。

## 构建

在本目录中运行 `lake build`。工具链见 [lean-toolchain](lean-toolchain)。本项目通过 Lake 依赖 Mathlib 和 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)。

## 许可

Apache-2.0（[LICENSE](LICENSE)）。复制和改编的代码的声明见 [NOTICE](NOTICE) 和 [THIRDPARTY-zh-hans.md](../THIRDPARTY-zh-hans.md)。
