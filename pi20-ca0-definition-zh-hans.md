[← Back](README-zh-hans.md) | [Chinese (Simplified)](pi20-ca0-definition-zh-hans.md) | [Chinese (Traditional)](pi20-ca0-definition-zh-hant.md) | [English](pi20-ca0-definition.md) | [Japanese](pi20-ca0-definition-ja.md) | [Korean](pi20-ca0-definition-ko.md)

# $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定义

本文档给出本仓库所用的三阶算术理论 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定义。
它是在 [lower.md 第 1.4 节](lower-zh-hans.md#14-理论与证明论序数) 的 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 中取 $`k = 0`$ 所得的理论。
在 Lean 中它是 `theory₃ 0`（[lean/OneYBounds/Theory3.lean](lean/OneYBounds/Theory3.lean)）。

## 1. 语言

$`\mathcal L_3`$ 是具有以下三种变量的语言。

| 种类 | 变量 |
|---|---|
| 数 | $`\xi, \eta`$ |
| 集合（类型 1） | $`V, W, Y`$ |
| 类（类型 2） | $`\mathcal X, \mathcal Y`$ |

- 函数符号为 $`0`$、$`S`$、$`+`$、$`\cdot`$。它们都是从数到数的函数。
- 关系符号有两个：数属于集合的 $`\xi \in V`$，以及集合属于类的 $`Y \in \mathcal X`$。
- 数、集合、类各自都有等号。

## 2. $`\Pi^2_0`$ 公式

$`\mathcal L_3`$ 的公式 $`\varphi`$ 是 $`\Pi^2_0`$ 公式，是指它满足以下两条。

- $`\varphi`$ 不含类的量词 $`\forall \mathcal X`$、$`\exists \mathcal X`$。
- $`\varphi`$ 不含类之间的等号 $`\mathcal X = \mathcal Y`$。

数与集合的量词、数与集合的等号、两个关系符号都可以自由使用。
因此类只作为自由变量出现在 $`Y \in \mathcal X`$ 的右边。

## 3. 公理

$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的公理是下面的 (A1)–(A10)，以及概括公理模式 (C1)、(C2)。

基本算术：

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

集合与类的外延性：

```math
\begin{aligned}
&\text{(A8)} && \forall V\, \forall W\, \bigl(\forall \xi\, (\xi \in V \leftrightarrow \xi \in W) \to V = W\bigr) \cr
&\text{(A9)} && \forall \mathcal X\, \forall \mathcal Y\, \bigl(\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y) \to \mathcal X = \mathcal Y\bigr)
\end{aligned}
```

集合形式的归纳法：

```math
\text{(A10)} \quad \forall V\, \bigl(0 \in V \land \forall \xi\, (\xi \in V \to S\xi \in V) \to \forall \xi\, (\xi \in V)\bigr)
```

概括公理：设 $`\varphi`$ 为 $`\Pi^2_0`$ 公式。

```math
\begin{aligned}
&\text{(C1)} && \exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi) \cr
&\text{(C2)} && \exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)
\end{aligned}
```

- 在 (C1) 中 $`\varphi`$ 不含 $`V`$。在 (C2) 中 $`\varphi`$ 不含 $`\mathcal X`$。
- $`\varphi`$ 可以含参数（数、集合、类的自由变量）。公理是把所有参数用全称量化封闭后得到的语句。

## 4. 注意

- (C1) 中的 $`\varphi`$ 可以自由地含集合的量词，所以 (C1) 包含 $`Z_2`$ 的全部概括公理。此外，(C1) 中的 $`\varphi`$ 可以含类的参数。
- 对一般的 $`k`$，$`\Pi^2_k`$ 公式是这样的前束范式：从 $`\forall`$ 开始交替排列至多 $`k`$ 个类量词块，其后接一个 $`\Pi^2_0`$ 公式。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 是把 (C1)、(C2) 中的 $`\varphi`$ 放宽为 $`\Pi^2_k`$ 公式所得的理论。
- lower.md 第 1.4 节只写了“不含类型 2 的量词的公式”，没有提到类之间的等号。本文档按照 Lean 的定义排除了等号。由 (A9)，$`\mathcal X = \mathcal Y`$ 与 $`\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y)`$ 等价，而后者是 $`\Pi^2_0`$ 公式。因此即使允许等号，理论也不变。
- 理论 $`T`$ 的证明论序数 $`|T|`$ 采用 Goucher 与 hzyhhzy 的定义（[lower.md 第 1.4 节](lower-zh-hans.md#14-理论与证明论序数)）。
- 本仓库以定理 B 证明 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$（[lower.md 第 4 节](lower-zh-hans.md#4-定理-b-的证明)）。这是纸面证明。Lean 中定义了 `theory₃ 0`，但没有使用它的定理。在 Lean 中证明的上界是关于 `theory₃ 1`（$`\Pi^2_1\text{-}\mathsf{CA}_0`$）的命题。

## 5. 与 Lean 的对应

| 本文档 | Lean（[Theory3.lean](lean/OneYBounds/Theory3.lean)） |
|---|---|
| $`\mathcal L_3`$ | `sig₃` |
| (A1)–(A7) | `axSuccNeZero`、`axSuccInj`、`axZeroOrSucc`、`axAddZero`、`axAddSucc`、`axMulZero`、`axMulSucc` |
| (A8)、(A9) | `axExtSet`、`axExtCls` |
| (A10) | `axInduction` |
| (C1)、(C2) | `theory₃.setComprehension`、`theory₃.classComprehension` |
| $`\Pi^2_0`$ 公式 | `Pi2 true 0`、`ClassFree` |
| $`\Pi^2_0\text{-}\mathsf{CA}_0`$ | `theory₃ 0` |

`Pi2 true 0 φ` 与 `ClassFree φ` 等价。这是因为在 `Pi2` 的规则中，生成下标为 0 的公式的只有 `matrix`。这个等价已在 Lean 中确认（`Pi2 true 0 φ ↔ ClassFree φ`，用 `cases` 证明）。
