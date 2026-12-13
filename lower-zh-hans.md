[← Back](README-zh-hans.md) | [Chinese (Simplified)](lower-zh-hans.md) | [Chinese (Traditional)](lower-zh-hant.md) | [English](lower.md) | [Japanese](lower-ja.md) | [Korean](lower-ko.md)

# 1-Y 序列的序数与 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ — 证明

本文档是 [README](README-zh-hans.md) 中命题的证明。
[hzyhhzy 的结果](https://github.com/hzyhhzy/proof-theoretic-ordinal-results)用
BMS（Bashicu matrix system，BM4）的行数表示了 $`\Pi^1_n\text{-}\mathsf{CA}_0`$ 的证明论序数。
本文把 BMS 嵌入 1-Y 序列，并把该结果以及 Goucher 关于 $`|Z_2|`$ 等于 BMS 的序数的结果转移到 1-Y 序列上。

## 0. 结论

记 $`q_m = (1,2,4,\ldots,2^m)`$。$`o(s)`$ 是 1-Y 序列 $`s`$ 的序数（1.2 节）。

- **定理 A。** 对每个 $`h \ge 1`$，$`\mathrm{rowLimit}(h) \le o(q_{h+1})`$。
- **推论。** 对每个 $`n`$，$`|\Pi^1_n\text{-}\mathsf{CA}_0| \le o(q_{n+2}) \lt  o((1,3))`$。并且 $`|Z_2| \le o((1,3)) \lt  |\text{1-Y}|`$。
- 据用户提供的信息，等式 $`o((1,3)) = |Z_2|`$ 也已被证明。本文不使用这个等式。
- **定理 B。** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。
- **答案。** 当 $`k = 0`$ 时 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 成立。实际上 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$。
- **上界（概要）。** $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$。证明的概要见 [upper.md](upper-zh-hans.md)。若它正确，则满足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的只有 $`k = 0`$（第 5 节）。

各命题的依据如下。

| 命题 | 依据 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$ | hzyhhzy 的 Lean 证明 `BMSBounds.pto_eq_rowLimit` |
| $`\sup_n \lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert`$（BMS 的序数） | hzyhhzy 的 `iSup_pto_eq_bms`、Goucher 的 `Z2BM4.z2_eq_bm4`（Lean） |
| 1-Y 展开的良基性、$`(G, \lt _{\mathrm{lex}})`$ 是良序、引理 2.2, 9.1, 命题 9.3 | Phyrion 的 Lean 证明 |
| $`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion 的 Lean 证明 `decode_encode`, `encode_expandY` |
| 引理 3.1（one-layer 的 1-Y = 0-Y） | 本文的纸面证明 + 计算机检验 |
| 引理 3.2–3.4、命题 3.5（阶梯映射） | 本文的纸面证明 + 计算机检验 |
| 引理 3.6（种子等式）、引理 3.7（转移） | 本文的纸面证明 + 计算机检验 |
| 定理 A 与推论的组装 | 本文的纸面证明 |
| 定理 B | 本文的纸面证明（标准的模型论论证） |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本文的概要（[upper.md](upper-zh-hans.md)）。已用 Lean 检验 |

本文的部分没有在 Lean 中形式化。计算机检验的范围见第 6 节。

## 1. 定义与已有结果

### 1.1 BMS

遵循 Goucher 的参考定义（`YesMetaZFC.BMS.expand`，[z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) 中的 `Z2BM4/Source/Foundation/BMS/Reference.lean`）。

矩阵 $`M`$ 是列的有限序列 $`(M_0, \ldots, M_x)`$。每一列是 $`\mathbb N^h`$ 的元素，$`M_i[r]`$ 是它的第 $`r`$ 行（$`0 \le r \lt  h`$）。忽略底端的全零行。用零行补充矩阵不会改变父项与展开（因为全零行没有父项，$`m_0`$ 不会取到该行及行号更大的行）。

**父项。** $`p_0(M; i)`$ 是满足 $`i' \lt  i`$ 且 $`M_{i'}[0] \lt  M_i[0]`$ 的最大的 $`i'`$。$`\mathrm{Anc}_r(M; i)`$ 是反复应用 $`p_r(M; \cdot)`$ 得到的 $`i`$ 的真 $`r`$-祖先的集合。$`p_{r+1}(M; i)`$ 是满足 $`i' \in \mathrm{Anc}_r(M; i)`$ 且 $`M_{i'}[r+1] \lt  M_i[r+1]`$ 的最大的 $`i'`$。若不存在符合条件者，则为未定义。$`\mathrm{Anc}_{r+1}(M;i) \subseteq \mathrm{Anc}_r(M;i)`$，并且若 $`p_r(M;i)`$ 未定义，则 $`p_{r+1}(M;i)`$ 也未定义。

**展开。** 设 $`x`$ 为最后一列的编号。$`m_0(M)`$ 是使 $`p_r(M; x)`$ 有定义的最大的 $`r`$。若 $`m_0(M)`$ 未定义，则令 $`M[N] = (M_0, \ldots, M_{x-1})`$。若有定义，则称 $`b = b(M) = p_{m_0}(M; x)`$ 为坏根。对 $`r \lt  m_0`$ 令 $`\Delta[r] = M_x[r] - M_b[r]`$，对 $`r \ge m_0`$ 令 $`\Delta[r] = 0`$。对 $`0 \le \eta \lt  x - b`$ 与 $`r`$，当以下两条都成立时令 $`a_\eta[r] = 1`$，否则令 $`a_\eta[r] = 0`$。

- $`r \lt  m_0`$
- $`\eta = 0`$ 或 $`b \in \mathrm{Anc}_r(M; b+\eta)`$

令 $`B_\nu = (M_{b+\eta} + \nu\,(a_\eta \cdot \Delta))_{0 \le \eta \lt  x-b}`$（$`a_\eta \cdot \Delta`$ 是逐分量的积），并令

```math
M[N] = (M_0, \ldots, M_{b-1})\, B_0\, B_1 \cdots B_N
```

（去掉底端的零行）。两种情形下都有 $`M[0] = (M_0, \ldots, M_{x-1})`$。

**生成矩阵与序。** 令 $`\mathrm{seed}(h) = (0^h)(1^h)`$。生成矩阵是从种子经展开得到的矩阵。$`A' \prec^+ A`$ 表示从 $`A`$ 进行 1 次以上非平凡的展开得到 $`A'`$（Goucher 的 `GeneratedStrictDescent`）。根据 Goucher 的 Lean 证明，$`\prec^+`$ 是生成矩阵上的严格良序（`bm4WellOrdered`）。令 $`\mathrm{rank}(A)`$ 为 $`A`$ 在序型中的位置（`Ordinal.typein`，hzyhhzy 的 `matrixRank`）。

**hzyhhzy 与 Goucher 的结果（Lean）。**

- $`\mathrm{rowLimit}(h)`$ 是高度 $`h`$ 以下的生成矩阵的序型。$`\mathrm{rowLimit}(h) = \mathrm{rank}(\mathrm{seed}(h+1)) = \sup_m (\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1)`$ 成立（`rowLimit_eq_seedRank`, `rowLimit_eq_iSup_diagonal`）。
- $`\mathrm{seed}(h+1)`$ 的真后代的高度不超过 $`h`$（`below_seed_iff_diagonal`, `diagonal_height`, `height_le_of_descent`）。
- $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$（`pto_eq_rowLimit`）。
- $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{bm4Ordinal} = |Z_2|`$（`iSup_pto_eq_bms`, `z2_eq_bm4`）。

**事实 1.1。** 对非空的生成矩阵 $`A`$，有 $`\mathrm{rank}(A) = \sup_N (\mathrm{rank}(A[N]) + 1)`$。
由于 $`\prec^+`$ 是良序，$`\mathrm{rank}(A)`$ 是 $`\mathrm{rank}(B)+1`$ 关于满足 $`B \prec^+ A`$ 的 $`B`$ 的上确界。这样的 $`B`$ 对某个 $`N`$ 满足 $`B = A[N]`$ 或 $`B \prec^+ A[N]`$（取从 $`A`$ 到 $`B`$ 的路径的第一步即可）。因此等式成立。

### 1.2 1-Y 序列

遵循 Phyrion 的论文 *Well-Founded Expansion and Lexicographic Well-Ordering for 1-Y*（[PDF](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/Well-Ordering%20of%20the%201-Y%20Sequence%20System.pdf)）第 2 节的定义。数值函数是 Lean 的 `OneY.Numeric.expand`。按分支的描述见 [study/05-1y-mountain.md](https://github.com/koteitan/1y-wo-por/blob/main/study/05-1y-mountain.md)。记号遵循 Phyrion 的论文。

$`\mathcal E`$ 是由空序列以及满足 $`s_0 = 1`$ 的正整数有限序列 $`s = (s_0, \ldots, s_x)`$ 组成的集合。

**山脉。** 把第 $`\lambda`$ 层第 $`r`$ 行中列 $`c`$ 的值记为 $`v^{(\lambda)}_r(c)`$，父项记为 $`P^{(\lambda)}_r(c)`$。省略层时指第 0 层。

- 第 0 层第 0 行的值是 $`s`$。$`P_0(c)`$ 是满足 $`s_{c'} \lt  s_c`$ 的最大的 $`c' \lt  c`$。
- 第 $`r+1`$ 行中有列 $`c`$ 的节点，当且仅当 $`P_r(c)`$ 有定义。其值为 $`v_{r+1}(c) = v_r(c) - v_r(P_r(c))`$。
- $`P_{r+1}(c)`$ 是 $`c`$ 的真 $`r`$-祖先 $`c'`$ 中，在第 $`r+1`$ 行有节点且满足 $`v_{r+1}(c') \lt  v_{r+1}(c)`$ 的最大者。
- $`H(c)`$ 是列 $`c`$ 的最高节点所在的行，$`U(c) = v_{H(c)}(c)`$ 是顶端值。下一层的值是 $`U`$，父项森林由 Phyrion 论文 2.1 节的 $`Q`$ 构造。

**坏根。** 若最后一列 $`x`$ 在第 0 层第 0 行没有父项，则展开删去 $`x`$。否则，存在唯一的配置 $`(K, d, y)`$，使得在第 $`K`$ 层第 $`d`$ 行中 $`x`$ 的父项为 $`y`$ 且差为 1。令 $`\ell = x - y`$。

**展开 $`E_N(s)`$。** 输出的宽度为 $`x + N\ell`$。把 $`c \ge x`$ 的列写成 $`c = y + \nu\ell + \eta`$（$`\nu \ge 1`$, $`0 \le \eta \lt  \ell`$），
并令 $`\mathrm{sh}_\nu(c') = c'`$（$`c' \lt  y`$）、$`\mathrm{sh}_\nu(c') = c' + \nu\ell`$（$`c' \ge y`$）。$`c \lt  x`$ 的列保持各层的高度与父项。$`c \ge x`$ 的列的高度 $`H'`$ 与父项 $`P'`$ 由以下规则决定。

1. 层 $`\lambda \gt  K`$：列 $`c`$ 是 $`y + \eta`$ 的副本。$`H'(c) = H^{(\lambda)}(y+\eta)`$，$`P'_r(c) = \mathrm{sh}_\nu(P^{(\lambda)}_r(y+\eta))`$。
2. 层 $`K`$：若 $`\eta \ge 1`$，则与 (1) 相同。若 $`\eta = 0`$，则令 $`H'(c) = H^{(K)}(y)`$，在 $`r \lt  d`$ 时令 $`P'_r(c) = \mathrm{sh}_{\nu-1}(P^{(K)}_r(x))`$，在 $`r \ge d`$ 时令 $`P'_r(c) = P^{(K)}_r(y)`$。
3. 层 $`\lambda \lt  K`$（轮廓的抬升）：令 $`f = H^{(\lambda)}(y)`$，$`e = H^{(\lambda)}(x) - f`$。若 $`\eta \ge 1`$，则令 $`\sigma = y + \eta`$, $`\nu' = \nu`$；若 $`\eta = 0`$，则令 $`\sigma = x`$, $`\nu' = \nu - 1`$。当 $`H^{(\lambda)}(\sigma) \ge f`$ 且 $`\sigma`$ 在第 $`f`$ 行所在的树的根为 $`y`$ 时，令 $`H'(c) = H^{(\lambda)}(\sigma) + \nu'e`$。父项在 $`r \lt  f`$ 时为 $`\mathrm{sh}_{\nu'}(P_r(\sigma))`$，在 $`f \le r \lt  f + \nu'e`$ 时为 $`P_f(\sigma) + \nu'\ell`$，在 $`r \ge f + \nu'e`$ 时为 $`P_{r - \nu'e}(\sigma) + \nu'\ell`$。其他情形下令 $`H'(c) = H^{(\lambda)}(\sigma)`$，$`P'_r(c) = \mathrm{sh}_{\nu'}(P_r(\sigma))`$。

值从最上层（全为 1）向下重构。第 $`\lambda`$ 层的顶端值是第 $`\lambda+1`$ 层的值，并且 $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$（$`r \lt  H'(c)`$）。输出是第 0 层的第 0 行。

**Phyrion 的结果（Lean）。**

- 定理 1.2：$`\prec`$（非平凡的展开）在 $`\mathcal E`$ 上是良基的。$`G`$（种子 $`(1,m)`$ 的全体后代）上的字典序是严格良序。
- 引理 2.2（规范重构）：从 $`E_N(s)`$ 重新构造山脉，会重现上述规则所指定的层、高度与父项。
- 引理 9.1：(i) 若 $`s \ne \emptyset`$，则 $`E_N(s) \lt _{\mathrm{lex}} s`$。(iii) 序列的前缀可以通过反复应用 $`E_0`$ 得到。
- 命题 9.3 与第 9 节中定理 1.2(iv) 的证明：在 $`G`$ 上 $`\lt _{\mathrm{lex}}`$ 与 $`\prec^+`$ 一致。并且 $`E_1((1, m+1)) = (1, m)`$。

**定义。** 令 $`|\text{1-Y}| := \mathrm{type}(G, \lt _{\mathrm{lex}})`$。对 $`s \in G`$，令 $`o(s)`$ 为 $`s`$ 的位置 $`\mathrm{type}(\lbrace u \in G : u \lt _{\mathrm{lex}} s \rbrace)`$。
由命题 9.3，若 $`u \in G`$ 满足 $`u \prec^+ s`$，则 $`o(u) \lt  o(s)`$。此外 $`o(s) = \sup_N (o(E_N(s)) + 1)`$ 成立。

### 1.3 0-Y 序列与 $`D`$, $`F`$

遵循 Phyrion 的 [0Y-BMS-equivalence-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/0Y-BMS-equivalence-proof.md) 与 Lean 的命名空间 `ZeroY`。

**0-Y 的山脉。** 如下定义值 $`v^0_r(c)`$ 与父项 $`P^0_r(c)`$。

- 第 0 行与 1-Y 相同。
- 若 $`P^0_r(c)`$ 有定义，则令 $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(P^0_r(c))`$，否则令 $`v^0_{r+1}(c) = 1`$。
- $`P^0_{r+1}(c)`$ 是反复应用 $`P^0_r`$ 得到的 $`c`$ 的真祖先集合 $`\mathrm{Anc}^0_r(c)`$ 的元素 $`c'`$ 中，满足 $`v^0_{r+1}(c') \lt  v^0_{r+1}(c)`$ 的最大者。

与 1-Y 的区别在于，在 0-Y 中每一列在所有行上都有值。值全都不小于 1。

**$`D`$ 与 $`F`$。** $`D(s)`$ 的列 $`c`$ 是 $`(\mathrm{depth}^0_0(c), \mathrm{depth}^0_1(c), \ldots)`$。这里 $`\mathrm{depth}^0_r(c)`$ 是 $`c`$ 在 $`P^0_r`$ 的森林中的深度。$`F(M)`$ 定义如下。

```math
w_h(i) = 1,\qquad w_r(i) = w_{r+1}(i) + w_r(p_r(M; i))\ \ (p_r(M;i)\text{ 未定义时 } w_r(i) = w_{r+1}(i)),\qquad F(M) = w_0 .
```

**0-Y 的展开 $`E^0_N(s)`$**（Lean 的 `ZeroY.expandY`）：若 $`x`$ 在第 0 行没有父项，则删去 $`x`$。否则如下进行。

- 令 $`d^0`$ 为使 $`P^0_r(x)`$ 有定义的最大的 $`r`$，$`y^0 = P^0_{d^0}(x)`$，$`\ell = x - y^0`$。
- 输出的第 $`d^0`$ 行，是在列 $`0, \ldots, x-1`$ 的第 $`d^0`$ 行的值之后，接上 $`N`$ 个列 $`y^0, \ldots, x-1`$ 的第 $`d^0`$ 行的值的副本。
- $`r \lt  d^0`$ 的行通过 $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$（若没有父项，则 $`v'_r(c) = v'_{r+1}(c)`$）向下求出。$`P'_r`$ 与 1-Y 规则 2 中行号小于 $`d^0`$ 的部分是同一个式子。

**Phyrion 的结果（Lean）。** 对所有合法的 $`s`$，以下成立。

- $`F(D(s)) = s`$（`decode_encode`）
- $`D(E^0_N(s)) = D(s)[N]`$（`encode_expandY`；不假设标准生成性）

### 1.4 理论与证明论序数

$`\mathcal L_3`$ 是具有数、集合（类型 1）、集合的集合（类型 2，称为类）三种类别的语言。$`\Pi^2_k`$ 公式是这样的公式：类型 2 的量词以 $`\forall\exists\cdots`$（$`k`$ 个交替块）的前束形式排列，其后接不含类型 2 的量词的公式。数与集合的量词可以自由使用。

$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的公理如下。

- 基本算术
- 外延性
- 集合形式的归纳公理 $`\forall V\,(0 \in V \land \forall \xi\,(\xi \in V \to \xi+1 \in V) \to \forall \xi\, \xi \in V)`$
- 类型 1 与类型 2 的概括公理：$`\exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi)`$ 与 $`\exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)`$。$`\varphi`$ 是带参数的 $`\Pi^2_k`$ 公式。

$`|T|`$ 采用 Goucher 与 hzyhhzy 的定义（由算术比较公式给出的 $`\mathbb N`$ 上的递归线性序 $`\prec`$ 中，$`T`$ 能导出其最小元原理 $`\mathrm{WO}(\prec)`$ 的那些序的序型的上确界）。$`\mathrm{WO}(\prec)`$ 是 $`\mathcal L_2`$ 的语句。

## 2. 主要结果

**定理 A。** 对每个 $`h \ge 1`$，$`\mathrm{rowLimit}(h) \le o(q_{h+1})`$。

**推论。** 对每个 $`n \ge 0`$，以下成立。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1) \le o(q_{n+2}) < o((1,3)),\qquad |Z_2| = \sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,3)) < o((1,4)) < |\text{1-Y}| .
```

*证明。* 等式是 hzyhhzy 与 Goucher 的结果。由于 $`q_{n+2} = E_{n+2}((1,3))`$（引理 3.6），有 $`q_{n+2} \prec^+ (1,3)`$。并且 $`(1,3) = E_1((1,4)) \prec^+ (1,4)`$。 $`\square`$

**定理 B。** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。

**答案。** 由定理 B 与推论，$`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$。因此取 $`k = 0`$ 即可。

## 3. 定理 A 的证明

### 3.1 one-layer 的 1-Y 序列

**定义。** 称 $`s \in \mathcal E`$ 为 one-layer，是指在第 0 层的所有列 $`c`$ 上都有 $`U(c) = 1`$。此时第 1 层的值全为 1，第 1 层及以上没有父项的边。

**引理 3.1。** 设 $`s`$ 为非空的 one-layer 序列。

- (a) 若 $`r \le H(c)`$，则 $`v^0_r(c) = v_r(c)`$；若 $`r \lt  H(c)`$，则 $`P^0_r(c) = P_r(c)`$。若 $`r \ge H(c)`$，则 $`v^0_r(c) = 1`$，且 $`P^0_r(c)`$ 未定义。
- (b) 当 $`x`$ 在第 0 行有父项时，1-Y 的坏根为 $`(K, d, y) = (0, H(x) - 1, P_{H(x)-1}(x))`$。0-Y 的展开位置也是 $`(d^0, y^0) = (d, y)`$。
- (c) $`E_N(s) = E^0_N(s)`$。
- (d) $`E_N(s)`$ 是 one-layer 的。

*证明。* (a) 对 $`r`$ 归纳。第 0 行两者相同。假设在第 $`r`$ 行成立，考虑列 $`c`$。

- 若 $`r \lt  H(c)`$，则 $`c' = P_r(c) = P^0_r(c)`$，并且 $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(c') = v_{r+1}(c)`$。
- 若 $`r \ge H(c)`$，则 $`P^0_r(c)`$ 未定义，故 $`v^0_{r+1}(c) = 1`$。在 $`r + 1 \gt  H(c)`$ 时不存在比值 1 更小的值，所以 $`P^0_{r+1}(c)`$ 也未定义。

剩下的是 $`r + 1 \le H(c)`$ 的列在第 $`r+1`$ 行的父项。由归纳假设，$`c`$ 在第 $`r`$ 行的祖先链 $`g_1 \gt  g_2 \gt  \cdots \gt  g_\mu`$ 在两者中相同。$`g_1, \ldots, g_{\mu-1}`$ 在第 $`r`$ 行有父项，所以在第 $`r+1`$ 行有节点，且其值在两者中相等。根 $`g_\mu`$ 在 1-Y 中在第 $`r+1`$ 行没有节点，在 0-Y 中 $`v^0_{r+1}(g_\mu) = 1`$。

两个父项不同，仅当 $`g_1, \ldots, g_{\mu-1}`$ 都不满足条件且 $`v_{r+1}(c) \gt  1`$。此时在 1-Y 中 $`c`$ 在第 $`r+1`$ 行没有父项，所以 $`H(c) = r+1`$，从而 $`v_{r+1}(c) = U(c) = 1`$，矛盾。

(b) 若 $`r + 1 \lt  H(x)`$，则 $`x`$ 在第 $`r+1`$ 行有父项，所以差 $`v_{r+1}(x)`$ 大于 $`v_{r+1}(P_{r+1}(x)) \ge 1`$。在 $`r = H(x) - 1`$ 时差为 $`U(x) = 1`$。在第 1 层及以上 $`x`$ 没有父项，所以配置只有这一个。在 0-Y 中，由 (a)，使 $`P^0_r(x)`$ 有定义的最大的 $`r`$ 是 $`H(x) - 1`$。

(c) 由规则 1，第 1 层及以上的输出的高度全为 0。因此输出的第 0 层的顶端值全为 1。$`c \lt  x`$ 的列两者都返回 $`s_c`$。对 $`c \ge x`$，以下三点成立。

- 在行号小于 $`d`$ 的行中，两者的父项的式子相同（规则 2 与 1.3 节）。
- 父项有定义的行，由 (a) 在两者中一致。
- 第 $`d`$ 行的值在 0-Y 中是 $`v^0_d(\text{副本的源列})`$。在 1-Y 中，行号不小于 $`d`$ 的行中的父项是把原列的父项经 $`\mathrm{sh}_\nu`$ 映射所得（$`\eta = 0`$ 时就是 $`P_r(y)`$ 本身），所以从顶端 1 向下追溯，得到同样的值 $`v_d(\text{副本的源列})`$。这可以对列归纳证明。

因此行号小于 $`d`$ 的行的值也一致。

(d) 由 Phyrion 的引理 2.2，$`E_N(s)`$ 的山脉具有所指定的高度与父项。因此第 0 层的顶端值是重构中所用的值 1。 $`\square`$

### 3.2 阶梯映射

设 $`h \ge 2`$。用 $`\pi_j[r] = \max(j - r, 0)`$ 定义 $`\pi_j \in \mathbb N^h`$。对列 $`\gamma \in \mathbb N^h`$，令 $`\hat\gamma[r] = \gamma[r] + (h - 1 - r)`$。对高度 $`h`$ 以下的矩阵 $`X = (X_0, \ldots, X_x)`$，定义

```math
\mathrm{St}_h(X) = (\pi_0, \pi_1, \ldots, \pi_{h-2},\ \hat X_0, \ldots, \hat X_x)
```

$`X`$ 的列编号 $`i`$ 被移到 $`\mathrm{St}_h(X)`$ 的列编号 $`\hat\imath = i + h - 1`$。编号为 $`0, \ldots, h-2`$ 的列称为前缀列。令 $`\mathrm{St}_1(X) = X`$。

$`R_m`$ 是 $`m`$ 行的矩阵 $`(\pi_0, \pi_1, \ldots, \pi_m)`$（这里 $`\pi_j \in \mathbb N^m`$）。

**引理 3.2（前缀列的链）。** 考虑前 $`h - 1`$ 列为 $`\pi_0, \ldots, \pi_{h-2}`$ 的高度 $`h`$ 的矩阵 $`M`$，以及 $`0 \le r \le h-2`$, $`1 \le j \le h-2`$。若 $`j \ge r+1`$，则 $`p_r(M; j) = j - 1`$；若 $`j \le r`$，则 $`p_r(M; j)`$ 未定义。因此当 $`j \gt  r`$ 时 $`\mathrm{Anc}_r(M; j) = \lbrace r, r+1, \ldots, j-1 \rbrace`$。

*证明。* 父项只由左边的列决定。对 $`r`$ 归纳证明。$`\pi_j[r] = j - r`$（$`j \ge r`$），且 $`\pi_{j-1}[r] = j-1-r \lt  j - r`$。由归纳假设，$`j - 1 \in \mathrm{Anc}_{r-1}(M;j)`$。在 $`j \le r`$ 时 $`\pi_j[r] = 0`$。 $`\square`$

**引理 3.3（阶梯映射的链）。** 设 $`X`$ 为高度 $`h`$ 以下的任意矩阵，$`S = \mathrm{St}_h(X)`$，$`J_r = \lbrace r, r+1, \ldots, h-2 \rbrace`$。对 $`X`$ 的每一列 $`i`$，以下成立。

- (i) 当 $`0 \le r \le h - 2`$ 时，若 $`p_r(X; i)`$ 有定义，则 $`p_r(S; \hat\imath) = \widehat{p_r(X; i)}`$；若未定义，则 $`p_r(S; \hat\imath) = h - 2`$。并且 $`\mathrm{Anc}_r(S; \hat\imath) = \widehat{\mathrm{Anc}_r(X; i)} \cup J_r`$。
- (ii) 若 $`p_{h-1}(X; i)`$ 有定义，则 $`p_{h-1}(S; \hat\imath) = \widehat{p_{h-1}(X; i)}`$。

*证明。* 对 $`r`$ 归纳证明 (i)。父项的候选在链中按编号从大到小（从近到远）的顺序检查。$`\hat X`$ 的列都在所有前缀列的右边。在第 $`r`$ 行比较 $`\hat X`$ 的列之间的结果，由于共同的加量 $`h-1-r`$ 相互抵消，与在 $`X`$ 中的比较相同。

- $`r = 0`$：若在 $`X`$ 中有父项，则其像是最近的候选。若没有，则左边的 $`\hat X`$ 的列在第 0 行的值都不小于 $`\hat X_i[0]`$。另一方面，$`\pi_{h-2}[0] = h-2 \lt  h-1 \le \hat X_i[0]`$，所以父项是 $`h - 2`$。
- $`1 \le r \le h-2`$：由归纳假设，链在 $`\widehat{\mathrm{Anc}_{r-1}(X;i)}`$ 之后接着 $`J_{r-1} \ni h-2`$。若在 $`X`$ 中有父项，则其像为父项。若没有，则对第一个前缀列 $`h-2`$ 有 $`\pi_{h-2}[r] = h-2-r \lt  h-1-r \le \hat X_i[r]`$，所以 $`h-2`$ 是父项。

由引理 3.2，链的后半部分是 $`J_r`$。

(ii) 由 (i)，第 $`h-2`$ 行的链中 $`\hat X`$ 的部分在前。比较与 $`X`$ 中相同，所以 $`X`$ 中父项的像成为父项。 $`\square`$

**引理 3.4（下降路径）。** 设 $`h \ge 2`$。设 $`X`$ 为高度 $`h`$ 以下的非空矩阵，$`x`$ 为其最后一列，$`S = \mathrm{St}_h(X)`$。假设 $`t := m_0(X)`$ 有定义，令 $`b = b(X)`$。对 $`z \in \mathbb N^h`$，把将 $`S`$ 的最后一列替换为 $`z`$ 所得的矩阵记为 $`S\langle z \rangle`$。考虑如下集合。

```math
\mathcal Z = \lbrace z : z[r] = \hat X_x[r]\ (r \le t),\ z[r] \le \hat X_x[r]\ (r > t) \rbrace
```

对 $`z \in \mathcal Z`$，以下成立。

- (i) 若 $`r \le t`$，则 $`p_r(S\langle z \rangle; \hat x) = \widehat{p_r(X; x)}`$。
- (ii) 若 $`r \gt  t`$，则 $`p_r(S\langle z \rangle; \hat x)`$ 未定义或为前缀列。
- (iii) 若 $`m_0(S\langle z \rangle) = t`$，则对所有 $`N`$ 有 $`S\langle z \rangle[N] = \mathrm{St}_h(X[N])`$。
- (iv) 设 $`\rho := m_0(S\langle z \rangle) \gt  t`$，令 $`j := b(S\langle z \rangle)`$。此时把 $`S\langle z \rangle[1]`$ 最右端的列用 $`[0]`$ 逐个删去，恢复到原来的列数，就得到 $`S\langle z' \rangle`$。这里 $`z'[r] = z[r]`$（$`r \lt  \rho`$），$`z'[r] = \pi_j[r]`$（$`r \ge \rho`$）。并且 $`z' \in \mathcal Z`$ 且 $`z' \lt _{\mathrm{lex}} z`$ 成立。

*证明。*
(i) 第 $`r`$ 行的父项只由第 $`0, \ldots, r`$ 行决定，而 $`z`$ 在这些行上与 $`\hat X_x`$ 相等。因此由引理 3.3 得出（若 $`r = t = h-1`$，则使用 3.3(ii)）。

(ii) 当 $`r = t + 1`$（$`\le h-1`$，因此 $`t \le h-2`$）时，由 (i) 与引理 3.3，链为 $`\widehat{\mathrm{Anc}_t(X; x)} \cup J_t`$。若某个 $`\hat c`$ 满足条件，则由 $`\hat X_c[t+1] \lt  z[t+1] \le \hat X_x[t+1]`$ 得 $`X_c[t+1] \lt  X_x[t+1]`$。这意味着在 $`X`$ 中 $`x`$ 在第 $`t+1`$ 行有父项，与 $`t`$ 的最大性矛盾。$`r \ge t + 2`$ 时对 $`r`$ 归纳。若第 $`r-1`$ 行的父项是前缀列 $`j'`$，则链为 $`\lbrace j' \rbrace \cup \mathrm{Anc}_{r-1}(j')`$，由引理 3.2，它们全是前缀列。

(iii) 由 (i)，坏根是 $`\hat b`$。好部分是前缀列与 $`\hat X_0, \ldots, \hat X_{b-1}`$。上升的行是 $`r \lt  t \le h - 1`$，而由引理 3.3(i)，$`\hat b \in \mathrm{Anc}_r(S\langle z\rangle; \widehat{b+\eta})`$ 与 $`b \in \mathrm{Anc}_r(X; b+\eta)`$ 等价。$`\Delta[r] = z[r] - \hat X_b[r] = X_x[r] - X_b[r]`$ 也与 $`X`$ 中相同。由于 $`\hat\gamma + \nu\,(a_\eta \cdot \Delta) = \widehat{\gamma + \nu\,(a_\eta \cdot \Delta)}`$，展开的结果是在前缀列之后接上 $`X[N]`$ 的像。

(iv) 由规则，块 $`B_1`$ 的第一列是 $`\pi_j + \Delta`$，其中 $`\Delta[r] = z[r] - \pi_j[r]`$（$`r \lt  \rho`$）。按原来的列数截断，剩下好部分、$`B_0`$ 与 $`\pi_j + \Delta`$。因此 $`z'`$ 如命题所述。

- 由于 $`\rho \gt  t`$，行号不超过 $`t`$ 的行不变。
- 在 $`r \gt  t`$ 时 $`z'[r] \le \max(h-2-r, 0) \le h - 1 - r \le \hat X_x[r]`$。因此 $`z' \in \mathcal Z`$。
- $`\pi_j`$ 是第 $`\rho`$ 行的父项，所以 $`z'[\rho] = \pi_j[\rho] \lt  z[\rho]`$，而在它之上的行都相等。因此 $`z' \lt _{\mathrm{lex}} z`$。

每一步都是展开 $`[1]`$ 与 $`[0]`$ 的重复，所以是 BMS 的下降。 $`\square`$

**命题 3.5（模拟）。** 设 $`h \ge 1`$，$`X`$ 为高度 $`h`$ 以下的非空矩阵，$`N \in \mathbb N`$。则 $`\mathrm{St}_h(X[N])`$ 可以从 $`\mathrm{St}_h(X)`$ 经 1 次以上的 BMS 展开得到。

*证明。* 若 $`h = 1`$ 则显然。设 $`h \ge 2`$。

- 若 $`m_0(X)`$ 未定义，则 $`X[N]`$ 是删去 $`X`$ 的最后一列所得，所以 $`\mathrm{St}_h(X)[0] = \mathrm{St}_h(X[N])`$。
- 否则从 $`z_0 = \hat X_x \in \mathcal Z`$ 出发反复应用引理 3.4(iv)。$`z`$ 在 $`\mathbb N^h`$ 的字典序下严格减小，所以有限次后停止。停止时 $`m_0 = t`$，使用引理 3.4(iii)。 $`\square`$

这个引理不使用 $`X`$ 是生成矩阵这一事实。第 6 节的 `check-stair-any.js` 对任意矩阵确认这一点。

### 3.3 种子等式

**引理 3.6。**

- (i) $`E_m((1,3)) = q_m`$。
- (ii) $`q_m`$ 是 one-layer 的。
- (iii) $`D(q_m) = R_m`$。
- (iv) $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$。并且 $`\mathrm{St}_h(\mathrm{seed}(h+1)[0])`$ 是删去 $`R_{h+1}[0]`$ 的最后一列所得的矩阵。

*证明。*
(i) 在 $`(1,3)`$ 的第 0 层中 $`P_0(1) = 0`$、$`v_1(1) = 2`$，且 $`H = (0, 1)`$、$`U = (1, 2)`$。在第 1 层中 $`Q(1) = 0`$ 且差为 1，所以 $`(K, d, y) = (1, 0, 0)`$、$`\ell = 1`$。第 1 层及以上的输出的高度全为 0，所以第 0 层的顶端值全为 1。

在第 0 层（规则 3）中 $`f = 0`$、$`e = 1`$。列 $`i \ge 1`$ 满足 $`\nu = i`$, $`\eta = 0`$, $`\sigma = x`$, $`\nu' = i - 1`$，且位于轮廓之上，所以 $`H'(i) = i`$，并且对所有 $`r \lt  i`$ 有 $`P'_r(i) = i - 1`$。值由 $`v'_r(i) = v'_{r+1}(i) + v'_r(i-1)`$、$`v'_i(i) = 1`$ 决定。对 $`i`$ 归纳得 $`v'_r(i) = 2^{i-r}`$，从而 $`v'_0(i) = 2^i`$。

(ii) 在 $`q_m`$ 的第 0 层中，当 $`r \lt  i`$ 时 $`P_r(i) = i - 1`$、$`v_r(i) = 2^{i-r}`$。列 $`r+1`$ 在第 $`r+1`$ 行没有父项（候选 $`r`$ 在第 $`r+1`$ 行没有节点）。因此 $`H(i) = i`$、$`U(i) = 1`$。

(iii) 由 (ii) 与引理 3.1(a)，列 $`i`$ 在 $`P^0_r`$ 的森林中的深度为 $`\max(i - r, 0) = \pi_i[r]`$，且行号不小于 $`m`$ 的行中的深度全为 0。

(iv) $`R_{h+1}`$ 的最后一列 $`\pi_{h+1}`$ 满足 $`m_0 = h`$，坏根为 $`\pi_h`$，$`\Delta = (1, \ldots, 1, 0)`$。因此 $`R_{h+1}[m]`$ 是在 $`\pi_0, \ldots, \pi_{h-1}`$ 之后接上列 $`(h+\nu, h-1+\nu, \ldots, 1+\nu)`$（$`0 \le \nu \le m`$）所得的矩阵（第 $`h`$ 行为零，故去掉）。

另一方面，$`\mathrm{seed}(h+1)[m+1] = (0^h)(1^h)\cdots((m+1)^h)`$。其 $`\mathrm{St}_h`$ 像是在 $`\pi_0, \ldots, \pi_{h-2}`$ 之后接上 $`(\nu + h - 1, \ldots, \nu)`$（$`0 \le \nu \le m+1`$）。$`\nu = 0`$ 的列是 $`\pi_{h-1}`$，$`\nu \ge 1`$ 的列等于上式中取 $`\nu - 1`$ 所得的列。后半部分的命题也可由同样的计算得到。 $`\square`$

### 3.4 转移与秩的比较

**引理 3.7。** 设 $`h \ge 1`$，且 $`M`$ 可以从 $`R_{h+1}`$ 经有限次 BMS 展开得到。则以下成立。

- $`u = F(M)`$ 是 one-layer 的，$`D(u) = M`$，并且它是 $`q_{h+1}`$ 在 1-Y 中的后代。
- 对所有 $`N`$ 有 $`E_N(u) = F(M[N])`$。

*证明。* 对路径的长度归纳。在出发点，由引理 3.6，$`D(q_{h+1}) = R_{h+1}`$，且 $`q_{h+1}`$ 是 one-layer 的。若 $`M = D(u)`$ 且 $`u`$ 是 one-layer 的，则以下成立。

- 由 `encode_expandY`，$`M[N] = D(u)[N] = D(E^0_N(u))`$。
- 由引理 3.1(c)，$`E^0_N(u) = E_N(u)`$，并由引理 3.1(d)，它是 one-layer 的。
- 由 `decode_encode`，$`F(M[N]) = E_N(u)`$。 $`\square`$

**定理 A 的证明。** 固定 $`h \ge 1`$。令 $`\mathcal D_h`$ 为所有是 $`\mathrm{seed}(h+1)`$ 的真后代的生成矩阵的全体。它们的高度不超过 $`h`$。

首先，对 $`X \in \mathcal D_h`$，$`\mathrm{St}_h(X)`$ 可以从 $`R_{h+1}`$ 经展开得到。从 $`\mathrm{seed}(h+1)`$ 出发的路径的第一步用引理 3.6(iv) 处理，其余的每一步用命题 3.5 处理。因此由引理 3.7，$`F(\mathrm{St}_h(X)) \in G`$（$`q_{h+1} = E_{h+1}((1,3)) \in G`$）。

其次，对 $`\prec^+`$ 作良基归纳，证明 $`o(F(\mathrm{St}_h(X))) \ge \mathrm{rank}(X)`$。对每个 $`N`$，命题 3.5 给出从 $`\mathrm{St}_h(X)`$ 到 $`\mathrm{St}_h(X[N])`$ 的非空路径。由引理 3.7，$`F`$ 把它转移为 1-Y 中的非空路径。由引理 9.1(i)，每一步都是非平凡的，所以 $`F(\mathrm{St}_h(X[N])) \prec^+ F(\mathrm{St}_h(X))`$。因此

```math
o(F(\mathrm{St}_h(X))) \ge \sup_N \bigl(o(F(\mathrm{St}_h(X[N]))) + 1\bigr) \ge \sup_N \bigl(\mathrm{rank}(X[N]) + 1\bigr) = \mathrm{rank}(X)
```

（最后一个等号是事实 1.1）。

最后，由引理 3.6 与 3.7，以下成立。

- 若 $`m \ge 1`$，则 $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[m])) = E_{m-1}(q_{h+1})`$
- 若 $`m = 0`$，则 $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[0]))`$ 是 $`q_{h+1}`$ 的前缀

两者都是 $`q_{h+1}`$ 的真后代。因此

```math
\mathrm{rowLimit}(h) = \sup_m \bigl(\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1\bigr) \le \sup_m \bigl(o(F(\mathrm{St}_h(\mathrm{seed}(h+1)[m]))) + 1\bigr) \le o(q_{h+1})
```

即得。 $`\square`$

**注。** $`R_{h+1}`$（$`h \ge 1`$）不是 BMS 的生成矩阵。在生成矩阵上 $`\prec^+`$ 是全序（Goucher），并且展开使字典序严格下降。$`R_{h+1}`$ 的第 1 列是 $`(1, 0, \ldots, 0)`$，第 2 列 $`\pi_2`$ 的第 1 行是 1。因此 $`R_{h+1}`$ 在字典序下小于 $`\mathrm{seed}(2) = (0,0)(1,1)`$，且高度不小于 2。如果它是生成矩阵，就会是 $`\mathrm{seed}(2)`$ 的真后代，高度必须不超过 1。上面的论证只使用 BMS 的展开路径，不使用 $`R_{h+1}`$ 在 BMS 中的秩。秩是在 1-Y 一侧（$`o`$）与生成矩阵一侧（$`\mathrm{rank}`$）分别度量的。

## 4. 定理 B 的证明

由于 $`Z_2 \subseteq \Pi^2_0\text{-}\mathsf{CA}_0`$（$`\mathcal L_2`$ 的部分），有 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$。

反方向，我们证明对 $`\mathcal L_2`$ 的语句 $`\theta`$，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守扩张。设 $`(\mathfrak N, \mathcal S) \models Z_2`$ 为任意 Henkin 模型。令 $`\mathcal C`$ 为可以用带有来自 $`\mathfrak N \cup \mathcal S`$ 的参数的 $`\mathcal L_2`$ 公式在 $`(\mathfrak N, \mathcal S)`$ 上定义的 $`\mathcal S`$ 的子集的全体。

验证 $`(\mathfrak N, \mathcal S, \mathcal C) \models \Pi^2_0\text{-}\mathsf{CA}_0`$。对 $`\Pi^2_0`$ 公式中出现的类参数 $`\mathcal X_i`$，把原子公式 $`Y \in \mathcal X_i`$ 替换为其定义式。于是得到不含类型 2 的量词的 $`\mathcal L_2`$ 公式。

- 类型 1 的概括公理由 $`Z_2`$ 的概括公理得出。
- 类型 2 的概括公理得出的理由是：所得的集合族是可定义的，因而属于 $`\mathcal C`$。
- 归纳公理在 $`(\mathfrak N, \mathcal S)`$ 中成立。

若 $`Z_2 \nvdash \theta`$，则把 $`Z_2 + \lnot\theta`$ 的模型如此扩张，得到 $`\Pi^2_0\text{-}\mathsf{CA}_0 + \lnot\theta`$ 的模型。因此 $`\Pi^2_0\text{-}\mathsf{CA}_0 \nvdash \theta`$。由于 $`\mathrm{WO}(\prec)`$ 是 $`\mathcal L_2`$ 的语句，两个理论证明相同的 $`\mathrm{WO}(\prec)`$，从而 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。 $`\square`$

**注。**

- 在把类型 1 的概括公理限制为比 $`\Pi^2_0`$ 更弱的公式的版本中，理论只会变弱。因此 $`k=0`$ 的答案不变。
- 如果去掉下标 $`0`$，对 $`\mathcal L_3`$ 的全部公式允许归纳法，上面的论证就不成立。与 $`\mathsf{ACA}`$ 强于 $`\mathsf{ACA}_0`$ 类似，理论可能会变强。

## 5. 关于 $`k \ge 1`$

[upper.md](upper-zh-hans.md) 给出以下上界的证明概要。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

若 $`k \ge 1`$，则 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 包含 $`\Pi^2_1\text{-}\mathsf{CA}_0`$，所以 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \ge |\Pi^2_1\text{-}\mathsf{CA}_0| \gt |\text{1-Y}|`$。因此，若此概要正确，满足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的 $`k`$ 只有 $`0`$。

概要中的引理 A'（由供给语句导出良基性的部分）、引理 C'（在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型中构造满足供给语句的集合的部分）以及它们的结合，已用 Lean 检验。1-Y 展开的良基性使用 1y-wo-por 的 Lean 证明。

下界 $`|Z_2|`$ 与上界 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ 之间的区间很宽。以下是关于 1-Y 实际强度的推测，而不是证明。

1. 本文的下界方法经由 BMS，所以不能给出超过 $`|Z_2|`$（整个 BMS 的序数）的下界。超过 $`|Z_2|`$ 的路径经由 TBMS（超限 Bashicu 矩阵系统）。Phyrion 的 [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 在 Lean 中检查了 $`\mathrm{otp}(\mathrm{BMS}) \lt \mathrm{otp}(\mathrm{TBMS}) \lt |\text{1-Y}|`$（`TBMS.PTO.bms_tbms_oneY`）。在那里，$`\mathrm{otp}(\mathrm{TBMS})`$ 是大于 $`\omega`$、且对良序上的运算 $`L \mapsto F(L)`$ 封闭的最小序数（$`F(L)`$ 在 $`L`$ 上构造类似 BMS 的图式；`TBMS.PTO.least_closed`）。它也是 $`\mathsf{ACA}_0 + \lbrace \mathrm{WO}(F^n(\omega)) : n \ge 1 \rbrace`$ 的序数（`TBMS.PTO.exact_wo_pto`；理论的序数以接近第 1.4 节的形式定义）。这个理论的序数超过 $`|Z_2|`$，但其公理直接指名这些序本身。对于通常形式的理论，可以预期如下。$`F(L)`$ 对应于 $`Z_2 + \mathrm{WO}(L)`$，而 $`\mathrm{otp}(\mathrm{TBMS})`$ 是 $`\Pi^2_0\text{-}\mathsf{CA}_0'`$ 的序数。$`\Pi^2_0\text{-}\mathsf{CA}_0'`$ 是在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入“对每个 $`n`$，迭代 $`n`$ 次的满足类存在”所得的理论。低一层的类型中，它相当于 $`\mathsf{ACA}_0'`$：当 $`\alpha \ge \omega`$ 时，$`\mathsf{ACA}_0 + \mathrm{WO}(\alpha)`$ 的序数是大于 $`\alpha`$ 的最小 $`\varepsilon`$ 数，而对这个运算封闭、大于 $`\omega`$ 的最小序数是 $`\varepsilon_\omega = |\mathsf{ACA}_0'|`$。若这一预期正确，则 $`|Z_2| \lt |\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}|`$。上界 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \le \mathrm{otp}(\mathrm{TBMS})`$ 所缺少的步骤，是把 Goucher 的 z2_eq_bm4 中 $`|Z_2| \le \mathrm{otp}(\mathrm{BMS})`$ 的方向相对化：由 $`Z_2 + \mathrm{WO}(L)`$ 中最小元原理的推导，得到到 $`F(L)`$ 某一点之下的嵌入。这是 Goucher 的证明中把推导变为嵌入的方向（[IntrinsicZ2Ranking.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean)）。
2. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 能导出 $`Z_2`$ 的真值类的存在。这相当于 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 相对于 $`\mathsf{ACA}_0`$ 的位置（$`\psi_0(\Omega_\omega)`$ 相对于 $`\varepsilon_0`$），是从 $`|Z_2|`$ 出发的一大跳跃。
3. 上界已在 Lean 中降到 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$（[upper.md](upper-zh-hans.md) 第 7 节）。$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 是 $`\mathsf{ACA}_0^+`$ 的三阶类比。证明只使用长度为 $`\omega_1`$ 和 $`\omega`$ 的递归。既不使用选择公理，也不使用可构造层级。Phyrion 论文第 10 节也指出，良基性的集合论证明只使用可构造层级与真值谓词塔。
4. 1-Y 的行号取 $`\omega\cdot \lambda + r`$（$`\lambda`$ 为层）的形式，全都小于 $`\omega^2`$。在 BMS 中，行数达到 $`\omega`$ 时达到 $`|Z_2|`$。自然的看法是，小于 $`\omega^2`$ 的行相当于 $`Z_2`$ 之上的迭代（真值类的有限次叠加，以及将其汇总 $`\omega`$ 次所得的结果）。在低一层的类型中，这类迭代停留在 $`\mathsf{ACA}_0^+`$ 左右，达不到 $`\Pi^1_1\text{-}\mathsf{CA}_0`$。
5. 由第 1、3、4 项，可以预期 1-Y 的位置为 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$。第一个不等式是预期，第二个已在 Lean 中检查。低一层的类型中，这相当于从 $`|\mathsf{ACA}_0'| = \varepsilon_\omega`$ 到 $`|\mathsf{ACA}_0^+| = \varphi_2(\varepsilon_0)`$ 的区间。

如果用户本意是 $`\Pi^1_k`$，那么由推论，对所有 $`k`$ 都有 $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$。

## 6. 计算机检验

全部是 `tools/` 中的 Node.js 脚本，结果在 `results/` 中。

| 脚本 | 内容 | 范围 | 结果 |
|---|---|---|---|
| `check-engine.js` | 本文的 1-Y 实现 `oney.js` 与 Phyrion 的独立实现 `y1/engine.js` 一致 | 长度 $`\le 7`$、值 $`\le 9`$、$`N \le 3`$ 的全部序列 | 2,391,484 例一致，不一致 0 |
| `check-onelayer.js` | 引理 3.1(c)(d) | 长度 $`\le 7`$、值 $`\le 10`$ 的 one-layer 序列 5,957 个，$`N \le 3`$ | 23,828 例，失败 0 |
| `check-onelayer-desc.js` | 引理 3.1、$`q_m`$ 的后代是 one-layer | $`m \le 6`$、长度 $`\le 11`$、$`N \le 3`$ | 208,609 个序列、834,436 例，失败 0 |
| `check-seeds.js` | 引理 3.6 | $`m, h \le 14`$ | 269 例，失败 0 |
| `check-stair-any.js` | 引理 3.3、3.4（任意矩阵） | $`h=2`$：4 列、值 $`\le 3`$；$`h=3`$：4 列、值 $`\le 2`$；$`h=4`$：3 列、值 $`\le 3`$；$`h=5`$：3 列、值 $`\le 2`$ | 31,872,991 个矩阵，失败 0 |
| `check-simulation.js` | 在生成矩阵上贯通检验引理 3.6、命题 3.5、引理 3.7 | 见下表 | 失败 0 |

`check-simulation.js` 对 $`\mathrm{seed}(h+1)`$ 的真后代 $`X`$（展开的参数 $`\le 3`$）与 $`N \le 3`$ 确认以下几点。

- 对路径上的每个矩阵 $`M`$，$`D(F(M)) = M`$ 且 $`F(M)`$ 是 one-layer 的。
- $`E_N(F(M)) = F(M[N])`$。
- 路径的终点是 $`\mathrm{St}_h(X[N])`$。

| $`h`$ | 列数上限 | 矩阵数 | 情形 A / B / C | 失败 |
|---|---|---|---|---|
| 1 | 10 | 283 | 129 / 154 / 0 | 0 |
| 2 | 10 | 34,348 | 2,456 / 31,892 / 0 | 0 |
| 3 | 10 | 882,253 | 20,689 / 538,949 / 322,615 | 0 |
| 4 | 8 | 234,960 | 4,246 / 106,831 / 123,883 | 0 |
| 5 | 7 | 45,866 | 659 / 14,050 / 31,157 | 0 |

$`h = 4`$、列数上限 10 的运行因 50 分钟的时限而中止。中止之前没有失败的输出。

情形 A 是 $`m_0(X)`$ 未定义，B 是 $`m_0(X) \ge h-2`$，C 是 $`m_0(X) \lt  h - 2`$（经过引理 3.4(iv) 的步骤 1 次以上）。

## 7. 参考文献

1. hzyhhzy, *proof-theoretic-ordinal-results* (bms-bounds). <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
2. A. P. Goucher, *z2_eq_bm4*. <https://github.com/apgoucher/z2_eq_bm4> (rev fd800eccc0d345f9d23dddbe86781d92c0de86b0)
3. Phyrion, *1Y-Well-Ordering-Lean*（论文 PDF、0Y-BMS-equivalence-proof.md、`y1/engine.js`）。<https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
   ZFC 中的良基性证明：<https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
4. koteitan, *1y-wo-por*, study/05-1y-mountain.md. <https://github.com/koteitan/1y-wo-por>
5. R. Hunter, BMS 的良基性。<https://arxiv.org/abs/2307.04606>
6. MathOverflow 518288. <https://mathoverflow.net/q/518288>
7. Phyrion, *WO-PTO-Lean*（TBMS、以 WO-PTO 定义的理论的序数）。<https://github.com/Phyrion1343/WO-PTO-Lean> (rev b13ce446d7a25b6e7fe380502cfd370020b020e1)
