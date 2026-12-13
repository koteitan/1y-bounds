[← Back](README-zh-hant.md) | [Chinese (Simplified)](pi20-ca0-definition-zh-hans.md) | [Chinese (Traditional)](pi20-ca0-definition-zh-hant.md) | [English](pi20-ca0-definition.md) | [Japanese](pi20-ca0-definition-ja.md) | [Korean](pi20-ca0-definition-ko.md)

# $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定義

本文件是本儲存庫所使用的三階算術理論 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定義。
它是在 [lower.md 第 1.4 節](lower-zh-hant.md#14-理論與證明論序數) 的 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 中取 $`k = 0`$ 所得的理論。
在 Lean 中為 `theory₃ 0`（[lean/OneYBounds/Theory3.lean](lean/OneYBounds/Theory3.lean)）。

## 1. 語言

$`\mathcal L_3`$ 是具有以下三種變數的語言。

| 種類 | 變數 |
|---|---|
| 數 | $`\xi, \eta`$ |
| 集合（型 1） | $`V, W, Y`$ |
| 類（型 2） | $`\mathcal X, \mathcal Y`$ |

- 函數符號為 $`0`$、$`S`$、$`+`$、$`\cdot`$。它們都是從數到數的函數。
- 關係符號有兩個：數屬於集合的 $`\xi \in V`$，以及集合屬於類的 $`Y \in \mathcal X`$。
- 數、集合、類各自都有等號。

## 2. $`\Pi^2_0`$ 公式

$`\mathcal L_3`$ 的公式 $`\varphi`$ 為 $`\Pi^2_0`$，是指它滿足以下兩點。

- $`\varphi`$ 不含類的量詞 $`\forall \mathcal X`$、$`\exists \mathcal X`$。
- $`\varphi`$ 不含類之間的等號 $`\mathcal X = \mathcal Y`$。

數與集合的量詞、數與集合的等號、兩個關係符號都可以自由使用。
因此類只作為自由變數出現在 $`Y \in \mathcal X`$ 的右邊。

## 3. 公理

$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的公理是以下的 (A1)–(A10)，以及概括公理模式 (C1)、(C2)。

基本算術：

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

集合與類的外延性：

```math
\begin{aligned}
&\text{(A8)} && \forall V\, \forall W\, \bigl(\forall \xi\, (\xi \in V \leftrightarrow \xi \in W) \to V = W\bigr) \cr
&\text{(A9)} && \forall \mathcal X\, \forall \mathcal Y\, \bigl(\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y) \to \mathcal X = \mathcal Y\bigr)
\end{aligned}
```

集合形式的歸納法：

```math
\text{(A10)} \quad \forall V\, \bigl(0 \in V \land \forall \xi\, (\xi \in V \to S\xi \in V) \to \forall \xi\, (\xi \in V)\bigr)
```

概括公理：設 $`\varphi`$ 為 $`\Pi^2_0`$ 公式。

```math
\begin{aligned}
&\text{(C1)} && \exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi) \cr
&\text{(C2)} && \exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)
\end{aligned}
```

- 在 (C1) 中 $`\varphi`$ 不含 $`V`$。在 (C2) 中 $`\varphi`$ 不含 $`\mathcal X`$。
- $`\varphi`$ 可以含有參數（數、集合、類的自由變數）。公理是把參數全部以全稱量化封閉後所得的語句。

## 4. 附註

- (C1) 的 $`\varphi`$ 可以自由地含有集合的量詞，因此 (C1) 包含 $`Z_2`$ 的所有概括公理。此外，(C1) 的 $`\varphi`$ 可以含有類的參數。
- 一般 $`k`$ 的 $`\Pi^2_k`$ 公式，是把類的量詞區塊從 $`\forall`$ 開始交替排列至多 $`k`$ 個，其後接上 $`\Pi^2_0`$ 公式的前束形。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 是把 (C1)、(C2) 的 $`\varphi`$ 擴大為 $`\Pi^2_k`$ 公式所得的理論。
- lower.md 第 1.4 節只寫了「不含型 2 量詞的公式」，沒有提到類之間的等號。本文件配合 Lean 的定義，排除了等號。由 (A9)，$`\mathcal X = \mathcal Y`$ 與 $`\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y)`$ 等價，而後者是 $`\Pi^2_0`$ 公式。因此即使允許等號，理論也不變。
- 理論 $`T`$ 的證明論序數 $`|T|`$ 依照 Goucher 與 hzyhhzy 的定義（[lower.md 第 1.4 節](lower-zh-hant.md#14-理論與證明論序數)）。
- 本儲存庫以定理 B 證明 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$（[lower.md 第 4 節](lower-zh-hant.md#4-定理-b-的證明)）。這是紙本證明。Lean 中定義了 `theory₃ 0`，但沒有使用它的定理。以 Lean 證明的上界是關於 `theory₃ 1`（$`\Pi^2_1\text{-}\mathsf{CA}_0`$）的主張。

## 5. 與 Lean 的對應

| 本文件 | Lean（[Theory3.lean](lean/OneYBounds/Theory3.lean)） |
|---|---|
| $`\mathcal L_3`$ | `sig₃` |
| (A1)–(A7) | `axSuccNeZero`、`axSuccInj`、`axZeroOrSucc`、`axAddZero`、`axAddSucc`、`axMulZero`、`axMulSucc` |
| (A8)、(A9) | `axExtSet`、`axExtCls` |
| (A10) | `axInduction` |
| (C1)、(C2) | `theory₃.setComprehension`、`theory₃.classComprehension` |
| $`\Pi^2_0`$ 公式 | `Pi2 true 0`、`ClassFree` |
| $`\Pi^2_0\text{-}\mathsf{CA}_0`$ | `theory₃ 0` |

`Pi2 true 0 φ` 與 `ClassFree φ` 等價。這是因為在 `Pi2` 的規則中，產生下標 0 之公式的只有 `matrix`。這個等價已用 Lean 確認（`Pi2 true 0 φ ↔ ClassFree φ`，以 `cases` 證明）。
