[← Back](README-ja.md) | [Chinese (Simplified)](pi20-ca0-definition-zh-hans.md) | [Chinese (Traditional)](pi20-ca0-definition-zh-hant.md) | [English](pi20-ca0-definition.md) | [Japanese](pi20-ca0-definition-ja.md) | [Korean](pi20-ca0-definition-ko.md)

# $`\Pi^2_0\text{-}\mathsf{CA}_0`$ の定義

この文書は、本リポジトリで使う三階算術の理論 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ の定義である。
これは [lower.md の 1.4 節](lower-ja.md#14-理論と証明論的順序数) の $`\Pi^2_k\text{-}\mathsf{CA}_0`$ で $`k = 0`$ としたものである。
Lean では `theory₃ 0` ([lean/OneYBounds/Theory3.lean](lean/OneYBounds/Theory3.lean)) である。

## 1. 言語

$`\mathcal L_3`$ は次の三種の変数を持つ言語である。

| 種 | 変数 |
|---|---|
| 数 | $`\xi, \eta`$ |
| 集合 (型 1) | $`V, W, Y`$ |
| クラス (型 2) | $`\mathcal X, \mathcal Y`$ |

- 関数記号は $`0`$、$`S`$、$`+`$、$`\cdot`$ である。どれも数から数への関数である。
- 関係記号は、数が集合に属する $`\xi \in V`$ と、集合がクラスに属する $`Y \in \mathcal X`$ の二つである。
- 等号は数・集合・クラスのそれぞれにある。

## 2. $`\Pi^2_0`$ 論理式

$`\mathcal L_3`$ の論理式 $`\varphi`$ が $`\Pi^2_0`$ であるとは、次の二つを満たすことである。

- $`\varphi`$ はクラスの量化子 $`\forall \mathcal X`$、$`\exists \mathcal X`$ を含まない。
- $`\varphi`$ はクラスどうしの等号 $`\mathcal X = \mathcal Y`$ を含まない。

数と集合の量化子、数と集合の等号、二つの関係記号は自由に使える。
よってクラスは、自由変数として $`Y \in \mathcal X`$ の右辺にだけ現れる。

## 3. 公理

$`\Pi^2_0\text{-}\mathsf{CA}_0`$ の公理は、次の (A1)–(A10) と、内包公理の図式 (C1)、(C2) である。

基本算術:

```math
\begin{aligned}
&\text{(A1)} && \forall \xi\, (S\xi \ne 0) \cr
&\text{(A2)} && \forall \xi\, \forall \eta\, (S\xi = S\eta \to \xi = \eta) \cr
&\text{(A3)} && \forall \xi\, (\xi = 0 \lor \exists \eta\, (\xi = S\eta)) \cr
&\text{(A4)} && \forall \xi\, (\xi + 0 = \xi) \cr
&\text{(A5)} && \forall \xi\, \forall \eta\, (\xi + S\eta = S(\xi + \eta)) \cr
&\text{(A6)} && \forall \xi\, (\xi \cdot 0 = 0) \cr
&\text{(A7)} && \forall \xi\, \forall \eta\, (\xi \cdot S\eta = \xi \cdot \eta + \xi)
\end{aligned}
```

集合とクラスの外延性:

```math
\begin{aligned}
&\text{(A8)} && \forall V\, \forall W\, \bigl(\forall \xi\, (\xi \in V \leftrightarrow \xi \in W) \to V = W\bigr) \cr
&\text{(A9)} && \forall \mathcal X\, \forall \mathcal Y\, \bigl(\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y) \to \mathcal X = \mathcal Y\bigr)
\end{aligned}
```

集合形の帰納法:

```math
\text{(A10)} \quad \forall V\, \bigl(0 \in V \land \forall \xi\, (\xi \in V \to S\xi \in V) \to \forall \xi\, (\xi \in V)\bigr)
```

内包公理: $`\varphi`$ を $`\Pi^2_0`$ 論理式とする。

```math
\begin{aligned}
&\text{(C1)} && \exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi) \cr
&\text{(C2)} && \exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)
\end{aligned}
```

- (C1) では $`\varphi`$ は $`V`$ を含まない。(C2) では $`\varphi`$ は $`\mathcal X`$ を含まない。
- $`\varphi`$ はパラメータ (数・集合・クラスの自由変数) を含んでよい。公理は、パラメータをすべて全称量化で閉じた文である。

## 4. 注意

- (C1) の $`\varphi`$ は集合の量化子を自由に含むので、(C1) は $`Z_2`$ の内包公理をすべて含む。また (C1) の $`\varphi`$ はクラスのパラメータを含んでよい。
- 一般の $`k`$ の $`\Pi^2_k`$ 論理式は、クラスの量化子のブロックを $`\forall`$ から始めて $`k`$ 個まで交代させて並べ、その後に $`\Pi^2_0`$ 論理式を続けた冠頭形である。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ は (C1)、(C2) の $`\varphi`$ を $`\Pi^2_k`$ 論理式に広げたものである。
- lower.md の 1.4 節は「型 2 の量化子を含まない論理式」とだけ書き、クラスどうしの等号には触れていない。本文書は Lean の定義に合わせて、等号を除いた。(A9) により $`\mathcal X = \mathcal Y`$ は $`\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y)`$ と同値で、これは $`\Pi^2_0`$ 論理式である。よって等号を許しても理論は変わらない。
- 理論 $`T`$ の証明論的順序数 $`|T|`$ は、Goucher と hzyhhzy の定義による ([lower.md の 1.4 節](lower-ja.md#14-理論と証明論的順序数))。
- 本リポジトリは定理 B として $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$ を示す ([lower.md の 4 節](lower-ja.md#4-定理-b-の証明))。これは紙の証明である。Lean では `theory₃ 0` を定義しているが、これを使う定理はない。Lean で証明した上界は `theory₃ 1` ($`\Pi^2_1\text{-}\mathsf{CA}_0`$) についての主張である。

## 5. Lean との対応

| 本文書 | Lean ([Theory3.lean](lean/OneYBounds/Theory3.lean)) |
|---|---|
| $`\mathcal L_3`$ | `sig₃` |
| (A1)–(A7) | `axSuccNeZero`、`axSuccInj`、`axZeroOrSucc`、`axAddZero`、`axAddSucc`、`axMulZero`、`axMulSucc` |
| (A8)、(A9) | `axExtSet`、`axExtCls` |
| (A10) | `axInduction` |
| (C1)、(C2) | `theory₃.setComprehension`、`theory₃.classComprehension` |
| $`\Pi^2_0`$ 論理式 | `Pi2 true 0`、`ClassFree` |
| $`\Pi^2_0\text{-}\mathsf{CA}_0`$ | `theory₃ 0` |

`Pi2 true 0 φ` は `ClassFree φ` と同値である。`Pi2` の規則のうち添字 0 の式を作るのは `matrix` だけだからである。この同値は Lean で確かめた (`Pi2 true 0 φ ↔ ClassFree φ`、`cases` による証明)。
