[← Back](../README-ja.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 公式の ω-Y の順序型

このディレクトリでは、公式の ω-Y 数列の順序型 $`|\text{official ω-Y}|`$ を、weak magma の ω-Y 数列の順序型 $`|\text{weak ω-Y}|`$ と比べる。後者は [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) が Lean で求めた。次の等式を Lean で証明した。

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 状況

- 紙の証明：完了。作業ノートは [notes/](notes/)（日本語のみ）にある。証明の鎖の概要は [notes/24-status.md](notes/24-status.md)、その見直しは [notes/40-review.md](notes/40-review.md) にある。
- Lean で[順序型の等式](WyPto/Transfer/Cofinality.lean)を追加仮定なしで証明した。 `WyPto.omegaType_eq_weak`
- 数列をそのまま写すと、weak から公式への共終な順序埋め込みになる。種の順位の族も互いに共終である。 `WyPto.weakEmbedding_cofinal`, `WyPto.seeds_mutually_cofinal`
- [marker 規則と weak 展開の一致](notes/50-rmk-proof.md)を示した。[辺の細分](notes/51-subdivision.md)により展開後の親番号の一致と `HypRouteTotals` を証明した。
- [枠の間の比較](notes/45-transfer-lean.md)のうち、枠そのものの親番号の式を証明した。展開後の式は[根の位置と累積個数](notes/46-frame-cuts.md)（`HypFrameCuts`）に帰着した。 [`omegaType_eq_weak_of_cells_cuts`](WyPto/Transfer/FrameCuts.lean)
- [根の位置](notes/47-root-cases.md)をすべての高さと列について証明した。 [`LinkedFrames.root_cases`](WyPto/Transfer/RootCases.lean)
- 展開後の親番号列の一致は、[親ごとの挿入数の一致](notes/48-parent-totals.md)と同値である。 [`hypExpandedParents_iff_totals`](WyPto/Transfer/RouteTotals.lean)
- [weak の印の表](notes/49-marker-bucket.md)で marker の 3 つの判定を置き換えても出力は同じである。
- 上の定理はどれも、公理 `propext`、`Classical.choice`、`Quot.sound` だけに依存する。

## 構成

- [WyPto/](WyPto/)：Lean のソース。[WyPto/Official/](WyPto/Official/) は公式の展開で、[koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) から写した。
- [notes/](notes/)：作業ノート（日本語のみ）。

## ビルド

このディレクトリで `lake build` を実行する。ツールチェーンは [lean-toolchain](lean-toolchain) にある。Mathlib と [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) に Lake で依存する。

## ライセンス

Apache-2.0（[LICENSE](LICENSE)）。写したコードと手を加えたコードの表示は [NOTICE](NOTICE) と [THIRDPARTY-ja.md](../THIRDPARTY-ja.md) にある。
