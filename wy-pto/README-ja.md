[← Back](../README-ja.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 公式の ω-Y の順序型

## 主定理

公式の ω-Y 数列と weak-magma ω-Y 数列は、それぞれの規則で生成した数列を辞書式順序で並べると、同じ順序型を持つ。この共通の順序型は、理論 T の整列順序に関する証明論的順序数に等しい。

[WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) の記法を使い、ACA₀ に層 r ≥ 1、鍵の長さ k ≥ 0 のすべての有限帯の反射公理 F<sub>r,k</sub> を加えた理論を T とする。 |T|<sub>WO</sub> は、T が整礎性を証明できる計算可能な整列順序の順序型の上限を表す。

```math
\begin{aligned}
\mathrm{otp}(\omega\text{-Y}_{\mathrm{off}})&=\mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})\cr
&=|T|_{\mathrm{WO}}.
\end{aligned}
```

公式と weak-magma の種の順位の族は互いに共終である。どちらの順序で種を一つ選んでも、もう一方の順序にそれより順位が真に大きい種がある。種 [1,D+2] の公式での順位を a(D)、weak-magma での順位を b(D) とする。D と K は 0 を含む自然数とする。

```math
\begin{aligned}
&\forall D\ \exists K,\quad a(D) \lt b(K),\cr
&\forall K\ \exists D,\quad b(K) \lt a(D).
\end{aligned}
```

[Cofinality.lean](WyPto/Transfer/Cofinality.lean) の `WyPto.omegaType_eq_weak` と `WyPto.omegaType_eq_woPTO` が二つの等式を、`WyPto.seeds_mutually_cofinal` が相互共終性を証明する。

## 構成

- [WyPto/](WyPto/)：Lean のソース。[WyPto/Official/](WyPto/Official/) は公式の展開で、[koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por) から写した。
- [notes/](notes/)：作業ノート（日本語のみ）。

## ビルド

Git と [elan](https://github.com/leanprover/elan) をインストールする。リポジトリの取得から全体のビルドまで、次のコマンドで実行できる。

```sh
git clone https://github.com/koteitan/1y-bounds.git
cd 1y-bounds/wy-pto
lake build
```

リポジトリを取得済みなら、`wy-pto/` で `lake build` を実行する。初回は [lean-toolchain](lean-toolchain) で指定した Lean 4.33.1 と [lake-manifest.json](lake-manifest.json) に記録した依存パッケージを取得するため、ネットワーク接続が必要になる。

主定理とその依存先だけをビルドする場合は、`wy-pto/` で次を実行する。

```sh
lake build WyPto.Transfer.Cofinality
```

## ライセンス

Apache-2.0（[LICENSE](LICENSE)）。写したコードと手を加えたコードの表示は [NOTICE](NOTICE) と [THIRDPARTY-ja.md](../THIRDPARTY-ja.md) にある。
