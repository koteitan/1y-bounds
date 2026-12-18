[← Back](../README-zh-hant.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 官方 ω-Y 的序型

本目錄比較官方 ω-Y 數列的序型 $`|\text{official ω-Y}|`$ 與 weak magma ω-Y 數列的序型 $`|\text{weak ω-Y}|`$。後者由 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 在 Lean 中求得。我們在 Lean 中證明了以下等式。

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 現況

- 紙上證明：已完成。工作筆記在 [notes/](notes/)（僅日語）。證明鏈的概覽見 [notes/24-status.md](notes/24-status.md)，其複查見 [notes/40-review.md](notes/40-review.md)。
- 已在 Lean 中無附加假設地證明[序型相等](WyPto/Transfer/Cofinality.lean)。 `WyPto.omegaType_eq_weak`
- 保持數列不變的映射給出了從 weak 到官方的共尾序嵌入。兩族種子數列的秩也互相共尾。 `WyPto.weakEmbedding_cofinal`, `WyPto.seeds_mutually_cofinal`
- 已證明 [marker 規則與 weak 展開一致](notes/50-rmk-proof.md)。透過[細分邊](notes/51-subdivision.md)證明了展開後父編號的一致性及 `HypRouteTotals`。
- 在[框架間的比較](notes/45-transfer-lean.md)中，已證明框架本身的父節點欄號公式。展開後的公式已歸約為[根的位置和累計個數](notes/46-frame-cuts.md)（`HypFrameCuts`）。 [`omegaType_eq_weak_of_cells_cuts`](WyPto/Transfer/FrameCuts.lean)
- 已對所有高度和欄證明了[根的位置](notes/47-root-cases.md)。 [`LinkedFrames.root_cases`](WyPto/Transfer/RootCases.lean)
- 展開後的父節點編號序列相等，等價於[按父節點所在欄統計的插入數相等](notes/48-parent-totals.md)。 [`hypExpandedParents_iff_totals`](WyPto/Transfer/RouteTotals.lean)
- 用 [weak 的標記表](notes/49-marker-bucket.md)替換 marker 的三項判定後，輸出保持不變。
- 以上每個定理只依賴公理 `propext`、`Classical.choice` 和 `Quot.sound`。

## 結構

- [WyPto/](WyPto/)：Lean 原始碼。[WyPto/Official/](WyPto/Official/) 是官方展開，複製自 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)。
- [notes/](notes/)：工作筆記（僅日語）。

## 建置

在本目錄中執行 `lake build`。工具鏈見 [lean-toolchain](lean-toolchain)。本專案透過 Lake 依賴 Mathlib 和 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)。

## 授權

Apache-2.0（[LICENSE](LICENSE)）。複製和改編的程式碼的聲明見 [NOTICE](NOTICE) 和 [THIRDPARTY-zh-hant.md](../THIRDPARTY-zh-hant.md)。
