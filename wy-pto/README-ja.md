[← Back](../README-ja.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 公式の ω-Y の順序型

このディレクトリでは、公式の ω-Y 数列の順序型 $`|\text{official ω-Y}|`$ を、weak magma の ω-Y 数列の順序型 $`|\text{weak ω-Y}|`$ と比べる。後者は [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) が Lean で求めた。目標は次の等式である。

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 状況

- 紙の証明：完了。作業ノートは [notes/](notes/)（日本語のみ）にある。証明の鎖の概要は [notes/24-status.md](notes/24-status.md)、その見直しは [notes/40-review.md](notes/40-review.md) にある。
- Lean で示したこと：$`|\text{official ω-Y}| \le |\text{weak ω-Y}|`$（[WyPto/Total/Dynamics.lean](WyPto/Total/Dynamics.lean) の `WyPto.Dyn.omegaType_le_weak`）。
- Lean での等式：[WyPto/Cmp/RmkCells.lean](WyPto/Cmp/RmkCells.lean) の `WyPto.Cmp.omegaType_eq_weak_of_Cells_TR` が、次の 2 つの仮定から等式を示す。どちらも紙では示したが、Lean ではまだである。
  - `HypRmkCells`：写した列のそれぞれで、weak の規則と marker の規則は同じ節点を置く（[notes/12-leaves.md](notes/12-leaves.md) の命題 10.27。計画は [notes/44-rmk-lean.md](notes/44-rmk-lean.md)）。
  - `HypTRw`：枠 $`W_k`$ の性質 (TR⁺)（命題 10.68。計画は [notes/41-lean.md](notes/41-lean.md) §7）。
- 上の定理はどれも、公理 `propext`、`Classical.choice`、`Quot.sound` だけに依存する。

## 構成

- [WyPto/](WyPto/)：Lean のソース。[WyPto/Official/](WyPto/Official/) は公式の展開で、[koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) から写した。
- [notes/](notes/)：作業ノート（日本語のみ）。

## ビルド

このディレクトリで `lake build` を実行する。ツールチェーンは [lean-toolchain](lean-toolchain) にある。Mathlib と [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) に Lake で依存する。

## ライセンス

Apache-2.0（[LICENSE](LICENSE)）。写したコードと手を加えたコードの表示は [NOTICE](NOTICE) と [THIRDPARTY-ja.md](../THIRDPARTY-ja.md) にある。
