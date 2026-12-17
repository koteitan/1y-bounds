[← Back](../README-zh-hant.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 官方 ω-Y 的序型

本目錄比較官方 ω-Y 數列的序型 $`|\text{official ω-Y}|`$ 與 weak magma ω-Y 數列的序型 $`|\text{weak ω-Y}|`$。後者由 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 在 Lean 中求得。目標是

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 現況

- 紙上證明：已完成。工作筆記在 [notes/](notes/)（僅日語）。證明鏈的概覽見 [notes/24-status.md](notes/24-status.md)，其複查見 [notes/40-review.md](notes/40-review.md)。
- Lean 中已證明：$`|\text{official ω-Y}| \le |\text{weak ω-Y}|`$（[WyPto/Total/Dynamics.lean](WyPto/Total/Dynamics.lean) 中的 `WyPto.Dyn.omegaType_le_weak`）。
- Lean 中的等式：[WyPto/Cmp/RmkCells.lean](WyPto/Cmp/RmkCells.lean) 中的 `WyPto.Cmp.omegaType_eq_weak_of_Cells_TR` 由以下兩個假設推出等式。兩者都已在紙上證明，但尚未在 Lean 中證明：
  - `HypRmkCells`：在每個複製的行上，weak 規則與 marker 規則放置相同的節點（[notes/12-leaves.md](notes/12-leaves.md) 的命題 10.27；計畫見 [notes/44-rmk-lean.md](notes/44-rmk-lean.md)）。
  - `HypTRw`：框架 $`W_k`$ 的性質 (TR⁺)（命題 10.68；計畫見 [notes/41-lean.md](notes/41-lean.md) §7）。
- 以上每個定理只依賴公理 `propext`、`Classical.choice` 和 `Quot.sound`。

## 結構

- [WyPto/](WyPto/)：Lean 原始碼。[WyPto/Official/](WyPto/Official/) 是官方展開，複製自 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)。
- [notes/](notes/)：工作筆記（僅日語）。

## 建置

在本目錄中執行 `lake build`。工具鏈見 [lean-toolchain](lean-toolchain)。本專案透過 Lake 依賴 Mathlib 和 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)。

## 授權

Apache-2.0（[LICENSE](LICENSE)）。複製和改編的程式碼的聲明見 [NOTICE](NOTICE) 和 [THIRDPARTY-zh-hant.md](../THIRDPARTY-zh-hant.md)。
