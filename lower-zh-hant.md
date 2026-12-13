[← Back](README-zh-hant.md) | [Chinese (Simplified)](lower-zh-hans.md) | [Chinese (Traditional)](lower-zh-hant.md) | [English](lower.md) | [Japanese](lower-ja.md) | [Korean](lower-ko.md)

# 1-Y 數列的序數與 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ — 證明

本文件是 [README](README-zh-hant.md) 中主張的證明。
[hzyhhzy 的結果](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) 以 BMS（Bashicu matrix system, BM4）的列數表示了 $`\Pi^1_n\text{-}\mathsf{CA}_0`$ 的證明論序數。
本文把 BMS 嵌入 1-Y 數列，並把該結果，以及「$`|Z_2|`$ 等於 BMS 的序數」這一 Goucher 的結果，轉移到 1-Y 數列上。

## 0. 結論

記 $`q_m = (1,2,4,\ldots,2^m)`$。$`o(s)`$ 是 1-Y 數列 $`s`$ 的序數（第 1.2 節）。

- **定理 A.** 對每個 $`h \ge 1`$，$`\mathrm{rowLimit}(h) \le o(q_{h+1})`$。
- **推論.** 對每個 $`n`$，$`|\Pi^1_n\text{-}\mathsf{CA}_0| \le o(q_{n+2}) \lt  o((1,3))`$。此外 $`|Z_2| \le o((1,3)) \lt  |\text{1-Y}|`$。
- 根據使用者提供的資訊，等式 $`o((1,3)) = |Z_2|`$ 也已被證明。本文不使用此等式。
- **定理 B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。
- **答案.** 當 $`k = 0`$ 時 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 成立。實際上 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$。
- **上界（概要）.** $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$。證明概要見 [upper.md](upper-zh-hant.md)。若此成立，則滿足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的只有 $`k = 0`$（第 5 節）。

各主張的依據如下。

| 主張 | 依據 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$ | hzyhhzy 的 Lean 證明 `BMSBounds.pto_eq_rowLimit` |
| $`\sup_n \lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert`$（BMS 的序數） | hzyhhzy 的 `iSup_pto_eq_bms`、Goucher 的 `Z2BM4.z2_eq_bm4`（Lean） |
| 1-Y 展開的良基性、$`(G, \lt _{\mathrm{lex}})`$ 為良序、引理 2.2, 9.1、命題 9.3 | Phyrion 的 Lean 證明 |
| $`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion 的 Lean 證明 `decode_encode`, `encode_expandY` |
| 引理 3.1（one-layer 的 1-Y = 0-Y） | 本文的紙本證明 + 電腦檢驗 |
| 引理 3.2–3.4、命題 3.5（階梯映射） | 本文的紙本證明 + 電腦檢驗 |
| 引理 3.6（種子等式）、引理 3.7（轉移） | 本文的紙本證明 + 電腦檢驗 |
| 定理 A 與推論的組裝 | 本文的紙本證明 |
| 定理 B | 本文的紙本證明（標準的模型論論證） |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本文的概要（[upper.md](upper-zh-hant.md)）。已用 Lean 檢驗 |

本文的部分未以 Lean 形式化。電腦檢驗的範圍見第 6 節。

## 1. 定義與既有結果

### 1.1 BMS

依照 Goucher 的參考定義（`YesMetaZFC.BMS.expand`，[z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) 的 `Z2BM4/Source/Foundation/BMS/Reference.lean`）。

矩陣 $`M`$ 是行的有限序列 $`(M_0, \ldots, M_x)`$。每一行是 $`\mathbb N^h`$ 的元素，$`M_i[r]`$ 是其第 $`r`$ 列（$`0 \le r \lt  h`$）。忽略底端的全零列。即使以零列補齊矩陣，父項與展開也不變（因為全零列沒有父項，且 $`m_0`$ 不會落在該列以上）。

**父項.** $`p_0(M; i)`$ 是滿足 $`i' \lt  i`$ 且 $`M_{i'}[0] \lt  M_i[0]`$ 的最大 $`i'`$。$`\mathrm{Anc}_r(M; i)`$ 是重複套用 $`p_r(M; \cdot)`$ 所得的 $`i`$ 的真 $`r`$-祖先的集合。$`p_{r+1}(M; i)`$ 是滿足 $`i' \in \mathrm{Anc}_r(M; i)`$ 且 $`M_{i'}[r+1] \lt  M_i[r+1]`$ 的最大 $`i'`$。若不存在則為未定義。$`\mathrm{Anc}_{r+1}(M;i) \subseteq \mathrm{Anc}_r(M;i)`$，且若 $`p_r(M;i)`$ 未定義，則 $`p_{r+1}(M;i)`$ 也未定義。

**展開.** 令 $`x`$ 為最後一行的編號。$`m_0(M)`$ 是使 $`p_r(M; x)`$ 有定義的最大 $`r`$。若 $`m_0(M)`$ 未定義，則令 $`M[N] = (M_0, \ldots, M_{x-1})`$。若有定義，則稱 $`b = b(M) = p_{m_0}(M; x)`$ 為壞根。對 $`r \lt  m_0`$ 令 $`\Delta[r] = M_x[r] - M_b[r]`$，對 $`r \ge m_0`$ 令 $`\Delta[r] = 0`$。對 $`0 \le \eta \lt  x - b`$ 與 $`r`$，若以下兩者皆成立則令 $`a_\eta[r] = 1`$，否則令 $`a_\eta[r] = 0`$。

- $`r \lt  m_0`$
- $`\eta = 0`$ 或 $`b \in \mathrm{Anc}_r(M; b+\eta)`$

令 $`B_\nu = (M_{b+\eta} + \nu\,(a_\eta \cdot \Delta))_{0 \le \eta \lt  x-b}`$（$`a_\eta \cdot \Delta`$ 是逐分量的積），並令

```math
M[N] = (M_0, \ldots, M_{b-1})\, B_0\, B_1 \cdots B_N
```

（去除底端的零列）。在兩種情形下都有 $`M[0] = (M_0, \ldots, M_{x-1})`$。

**生成矩陣與序.** 令 $`\mathrm{seed}(h) = (0^h)(1^h)`$。生成矩陣是從種子經展開得到的矩陣。$`A' \prec^+ A`$ 表示從 $`A`$ 進行 1 次以上非平凡的展開可得到 $`A'`$（Goucher 的 `GeneratedStrictDescent`）。根據 Goucher 的 Lean 證明，$`\prec^+`$ 是生成矩陣上的嚴格良序（`bm4WellOrdered`）。$`\mathrm{rank}(A)`$ 是 $`A`$ 在序型上的位置（`Ordinal.typein`，hzyhhzy 的 `matrixRank`）。

**hzyhhzy 與 Goucher 的結果（Lean）.**

- $`\mathrm{rowLimit}(h)`$ 是高度不超過 $`h`$ 的生成矩陣的序型。$`\mathrm{rowLimit}(h) = \mathrm{rank}(\mathrm{seed}(h+1)) = \sup_m (\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1)`$ 成立（`rowLimit_eq_seedRank`, `rowLimit_eq_iSup_diagonal`）。
- $`\mathrm{seed}(h+1)`$ 的真後代的高度不超過 $`h`$（`below_seed_iff_diagonal`, `diagonal_height`, `height_le_of_descent`）。
- $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$（`pto_eq_rowLimit`）。
- $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{bm4Ordinal} = |Z_2|`$（`iSup_pto_eq_bms`, `z2_eq_bm4`）。

**事實 1.1.** 對非空的生成矩陣 $`A`$，有 $`\mathrm{rank}(A) = \sup_N (\mathrm{rank}(A[N]) + 1)`$。
由於 $`\prec^+`$ 是良序，$`\mathrm{rank}(A)`$ 是對滿足 $`B \prec^+ A`$ 的 $`B`$ 取 $`\mathrm{rank}(B)+1`$ 的上確界。這樣的 $`B`$ 對某個 $`N`$ 滿足 $`B = A[N]`$ 或 $`B \prec^+ A[N]`$（取從 $`A`$ 到 $`B`$ 之路徑的第一步即可）。因此等式成立。

### 1.2 1-Y 數列

依照 Phyrion 的論文 *Well-Founded Expansion and Lexicographic Well-Ordering for 1-Y*（[PDF](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/Well-Ordering%20of%20the%201-Y%20Sequence%20System.pdf)）第 2 節的定義。數值函數是 Lean 的 `OneY.Numeric.expand`。各分支的描述見 [study/05-1y-mountain.md](https://github.com/koteitan/1y-wo-por/blob/main/study/05-1y-mountain.md)。符號依照 Phyrion 的論文。

$`\mathcal E`$ 是由空序列，以及滿足 $`s_0 = 1`$ 的正整數有限序列 $`s = (s_0, \ldots, s_x)`$ 所組成的集合。

**山.** 第 $`\lambda`$ 層第 $`r`$ 列中行 $`c`$ 的值記為 $`v^{(\lambda)}_r(c)`$，父項記為 $`P^{(\lambda)}_r(c)`$。省略層時表示第 0 層。

- 第 0 層第 0 列的值是 $`s`$。$`P_0(c)`$ 是滿足 $`s_{c'} \lt  s_c`$ 的最大 $`c' \lt  c`$。
- 第 $`r+1`$ 列中行 $`c`$ 有節點，僅限於 $`P_r(c)`$ 有定義的時候。其值為 $`v_{r+1}(c) = v_r(c) - v_r(P_r(c))`$。
- $`P_{r+1}(c)`$ 是 $`c`$ 的真 $`r`$-祖先 $`c'`$ 中，在第 $`r+1`$ 列有節點且滿足 $`v_{r+1}(c') \lt  v_{r+1}(c)`$ 的最大者。
- $`H(c)`$ 是行 $`c`$ 最高節點所在的列，$`U(c) = v_{H(c)}(c)`$ 是頂端的值。下一層的值是 $`U`$，父項的森林由 Phyrion 論文第 2.1 節的 $`Q`$ 構成。

**壞根.** 若最後一行 $`x`$ 沒有第 0 層第 0 列的父項，則展開刪除 $`x`$。否則，恰有一個配置 $`(K, d, y)`$，使得在第 $`K`$ 層第 $`d`$ 列中 $`x`$ 的父項是 $`y`$ 且差為 1。令 $`\ell = x - y`$。

**展開 $`E_N(s)`$.** 輸出的寬度為 $`x + N\ell`$。把 $`c \ge x`$ 的行寫成 $`c = y + \nu\ell + \eta`$（$`\nu \ge 1`$, $`0 \le \eta \lt  \ell`$），並令
$`\mathrm{sh}_\nu(c') = c'`$（$`c' \lt  y`$）、$`\mathrm{sh}_\nu(c') = c' + \nu\ell`$（$`c' \ge y`$）。$`c \lt  x`$ 的行保持各層的高度與父項。$`c \ge x`$ 的行的高度 $`H'`$ 與父項 $`P'`$ 由以下規則決定。

1. 層 $`\lambda \gt  K`$：行 $`c`$ 是 $`y + \eta`$ 的複製。$`H'(c) = H^{(\lambda)}(y+\eta)`$、$`P'_r(c) = \mathrm{sh}_\nu(P^{(\lambda)}_r(y+\eta))`$。
2. 層 $`K`$：若 $`\eta \ge 1`$ 則與 (1) 相同。若 $`\eta = 0`$，則令 $`H'(c) = H^{(K)}(y)`$，在 $`r \lt  d`$ 時令 $`P'_r(c) = \mathrm{sh}_{\nu-1}(P^{(K)}_r(x))`$，在 $`r \ge d`$ 時令 $`P'_r(c) = P^{(K)}_r(y)`$。
3. 層 $`\lambda \lt  K`$（輪廓提升）：令 $`f = H^{(\lambda)}(y)`$、$`e = H^{(\lambda)}(x) - f`$。若 $`\eta \ge 1`$ 則令 $`\sigma = y + \eta`$, $`\nu' = \nu`$；若 $`\eta = 0`$ 則令 $`\sigma = x`$, $`\nu' = \nu - 1`$。當 $`H^{(\lambda)}(\sigma) \ge f`$，且 $`\sigma`$ 在第 $`f`$ 列所屬之樹的根為 $`y`$ 時，令 $`H'(c) = H^{(\lambda)}(\sigma) + \nu'e`$。父項在 $`r \lt  f`$ 時為 $`\mathrm{sh}_{\nu'}(P_r(\sigma))`$，在 $`f \le r \lt  f + \nu'e`$ 時為 $`P_f(\sigma) + \nu'\ell`$，在 $`r \ge f + \nu'e`$ 時為 $`P_{r - \nu'e}(\sigma) + \nu'\ell`$。其他情形則令 $`H'(c) = H^{(\lambda)}(\sigma)`$、$`P'_r(c) = \mathrm{sh}_{\nu'}(P_r(\sigma))`$。

值從最上層（全部為 1）往下重構。第 $`\lambda`$ 層的頂端值是第 $`\lambda+1`$ 層的值，且 $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$（$`r \lt  H'(c)`$）。輸出是第 0 層的第 0 列。

**Phyrion 的結果（Lean）.**

- 定理 1.2：$`\prec`$（非平凡的展開）在 $`\mathcal E`$ 上是良基的。$`G`$（種子 $`(1,m)`$ 的後代全體）上的字典序是嚴格良序。
- 引理 2.2（正準重構）：從 $`E_N(s)`$ 重新建構山，會重現上述規則所指定的層、高度與父項。
- 引理 9.1：(i) 若 $`s \ne \emptyset`$ 則 $`E_N(s) \lt _{\mathrm{lex}} s`$。(iii) 序列的前綴可由重複 $`E_0`$ 得到。
- 命題 9.3 與第 9 節中定理 1.2(iv) 的證明：在 $`G`$ 上 $`\lt _{\mathrm{lex}}`$ 與 $`\prec^+`$ 一致。此外 $`E_1((1, m+1)) = (1, m)`$。

**定義.** 令 $`|\text{1-Y}| := \mathrm{type}(G, \lt _{\mathrm{lex}})`$。對 $`s \in G`$，令 $`o(s)`$ 為 $`s`$ 的位置 $`\mathrm{type}(\lbrace u \in G : u \lt _{\mathrm{lex}} s \rbrace)`$。
由命題 9.3，若 $`u \in G`$ 滿足 $`u \prec^+ s`$，則 $`o(u) \lt  o(s)`$。此外 $`o(s) = \sup_N (o(E_N(s)) + 1)`$ 成立。

### 1.3 0-Y 數列與 $`D`$, $`F`$

依照 Phyrion 的 [0Y-BMS-equivalence-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/0Y-BMS-equivalence-proof.md) 與 Lean 的命名空間 `ZeroY`。

**0-Y 的山.** 如下定義值 $`v^0_r(c)`$ 與父項 $`P^0_r(c)`$。

- 第 0 列與 1-Y 相同。
- 若 $`P^0_r(c)`$ 有定義則令 $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(P^0_r(c))`$，否則令 $`v^0_{r+1}(c) = 1`$。
- $`P^0_{r+1}(c)`$ 是重複套用 $`P^0_r`$ 所得的 $`c`$ 的真祖先集合 $`\mathrm{Anc}^0_r(c)`$ 的元素 $`c'`$ 中，滿足 $`v^0_{r+1}(c') \lt  v^0_{r+1}(c)`$ 的最大者。

與 1-Y 的差別在於：在 0-Y 中，每一行在所有列上都有值。值全部在 1 以上。

**$`D`$ 與 $`F`$.** $`D(s)`$ 的行 $`c`$ 是 $`(\mathrm{depth}^0_0(c), \mathrm{depth}^0_1(c), \ldots)`$。其中 $`\mathrm{depth}^0_r(c)`$ 是 $`c`$ 在 $`P^0_r`$ 之森林中的深度。$`F(M)`$ 定義如下。

```math
w_h(i) = 1,\qquad w_r(i) = w_{r+1}(i) + w_r(p_r(M; i))\ \ (p_r(M;i)\text{ 未定義時 } w_r(i) = w_{r+1}(i)),\qquad F(M) = w_0 .
```

**0-Y 的展開 $`E^0_N(s)`$**（Lean 的 `ZeroY.expandY`）：若 $`x`$ 沒有第 0 列的父項，則刪除 $`x`$。否則如下進行。

- 令 $`d^0`$ 為使 $`P^0_r(x)`$ 有定義的最大 $`r`$，$`y^0 = P^0_{d^0}(x)`$，$`\ell = x - y^0`$。
- 輸出的第 $`d^0`$ 列，是在行 $`0, \ldots, x-1`$ 之第 $`d^0`$ 列的值之後，接上 $`N`$ 份行 $`y^0, \ldots, x-1`$ 之第 $`d^0`$ 列的值的複製。
- $`r \lt  d^0`$ 的列，以 $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$（若沒有父項則 $`v'_r(c) = v'_{r+1}(c)`$）往下求得。$`P'_r`$ 與 1-Y 規則 2 中第 $`d^0`$ 列之前的部分是相同的式子。

**Phyrion 的結果（Lean）.** 對所有合法的 $`s`$，以下成立。

- $`F(D(s)) = s`$（`decode_encode`）
- $`D(E^0_N(s)) = D(s)[N]`$（`encode_expandY`；不假設標準生成性）

### 1.4 理論與證明論序數

$`\mathcal L_3`$ 是具有數、集合（型 1）、集合的集合（型 2，稱為類）三個種類的多種類語言。$`\Pi^2_k`$ 公式是指：型 2 的量詞以 $`\forall\exists\cdots`$（$`k`$ 個交替區塊）的前束形排列，其後接著不含型 2 量詞的公式。數與集合的量詞可以自由使用。

$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的公理如下。

- 基本算術
- 外延性
- 集合形式的歸納法公理 $`\forall V\,(0 \in V \land \forall \xi\,(\xi \in V \to \xi+1 \in V) \to \forall \xi\, \xi \in V)`$
- 型 1 與型 2 的概括公理：$`\exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi)`$ 與 $`\exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)`$。$`\varphi`$ 是帶參數的 $`\Pi^2_k`$ 公式。

$`|T|`$ 採用 Goucher 與 hzyhhzy 的定義（以算術比較公式給出的 $`\mathbb N`$ 上的遞迴線性序 $`\prec`$ 之中，$`T`$ 能推導出其最小元原理 $`\mathrm{WO}(\prec)`$ 者的序型的上確界）。$`\mathrm{WO}(\prec)`$ 是 $`\mathcal L_2`$ 的語句。

## 2. 主要結果

**定理 A.** 對每個 $`h \ge 1`$，$`\mathrm{rowLimit}(h) \le o(q_{h+1})`$。

**推論.** 對每個 $`n \ge 0`$，以下成立。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1) \le o(q_{n+2}) < o((1,3)),\qquad |Z_2| = \sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,3)) < o((1,4)) < |\text{1-Y}| .
```

*證明.* 等號是 hzyhhzy 與 Goucher 的結果。由於 $`q_{n+2} = E_{n+2}((1,3))`$（引理 3.6），有 $`q_{n+2} \prec^+ (1,3)`$。此外 $`(1,3) = E_1((1,4)) \prec^+ (1,4)`$。 $`\square`$

**定理 B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。

**答案.** 由定理 B 與推論，$`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$。因此取 $`k = 0`$ 即可。

## 3. 定理 A 的證明

### 3.1 one-layer 的 1-Y 數列

**定義.** $`s \in \mathcal E`$ 為 one-layer，是指在第 0 層的所有行 $`c`$ 上 $`U(c) = 1`$。此時第 1 層的值全為 1，第 1 層以上沒有父項的邊。

**引理 3.1.** 設 $`s`$ 為非空的 one-layer 序列。

- (a) 若 $`r \le H(c)`$ 則 $`v^0_r(c) = v_r(c)`$，若 $`r \lt  H(c)`$ 則 $`P^0_r(c) = P_r(c)`$。若 $`r \ge H(c)`$ 則 $`v^0_r(c) = 1`$，且 $`P^0_r(c)`$ 未定義。
- (b) 當 $`x`$ 有第 0 列的父項時，1-Y 的壞根為 $`(K, d, y) = (0, H(x) - 1, P_{H(x)-1}(x))`$。0-Y 的展開位置也是 $`(d^0, y^0) = (d, y)`$。
- (c) $`E_N(s) = E^0_N(s)`$。
- (d) $`E_N(s)`$ 是 one-layer。

*證明.* (a) 對 $`r`$ 做歸納。第 0 列在兩者中相同。假設在第 $`r`$ 列成立，考慮行 $`c`$。

- 若 $`r \lt  H(c)`$，則 $`c' = P_r(c) = P^0_r(c)`$，且 $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(c') = v_{r+1}(c)`$。
- 若 $`r \ge H(c)`$，則 $`P^0_r(c)`$ 未定義，因此 $`v^0_{r+1}(c) = 1`$。在 $`r + 1 \gt  H(c)`$ 時不存在小於 1 的值，因此 $`P^0_{r+1}(c)`$ 也未定義。

剩下的是 $`r + 1 \le H(c)`$ 之行在第 $`r+1`$ 列的父項。$`c`$ 在第 $`r`$ 列的祖先鏈 $`g_1 \gt  g_2 \gt  \cdots \gt  g_\mu`$，由歸納假設在兩者中相同。$`g_1, \ldots, g_{\mu-1}`$ 在第 $`r`$ 列有父項，因此在第 $`r+1`$ 列有節點，且其值在兩者中相等。根 $`g_\mu`$ 在 1-Y 中於第 $`r+1`$ 列沒有節點，在 0-Y 中則 $`v^0_{r+1}(g_\mu) = 1`$。

兩個父項不同，僅限於 $`g_1, \ldots, g_{\mu-1}`$ 都不滿足條件，且 $`v_{r+1}(c) \gt  1`$ 的時候。此時在 1-Y 中 $`c`$ 沒有第 $`r+1`$ 列的父項，因此 $`H(c) = r+1`$，於是 $`v_{r+1}(c) = U(c) = 1`$，矛盾。

(b) 若 $`r + 1 \lt  H(x)`$，則 $`x`$ 在第 $`r+1`$ 列有父項，因此差 $`v_{r+1}(x)`$ 大於 $`v_{r+1}(P_{r+1}(x)) \ge 1`$。在 $`r = H(x) - 1`$ 時差為 $`U(x) = 1`$。在第 1 層以上 $`x`$ 沒有父項，因此配置只有這一個。在 0-Y 中由 (a)，使 $`P^0_r(x)`$ 有定義的最大 $`r`$ 是 $`H(x) - 1`$。

(c) 由規則 1，第 1 層以上輸出的高度全為 0。因此輸出之第 0 層的頂端值全為 1。$`c \lt  x`$ 的行在兩者中都回傳 $`s_c`$。對 $`c \ge x`$，以下三點成立。

- 在第 $`d`$ 列之前，兩者的父項的式子相同（規則 2 與第 1.3 節）。
- 父項有定義的列，由 (a) 在兩者中一致。
- 第 $`d`$ 列的值在 0-Y 中為 $`v^0_d(\text{複製來源})`$。在 1-Y 中，第 $`d`$ 列以上的父項是把原本之行的父項以 $`\mathrm{sh}_\nu`$ 映射所得（$`\eta = 0`$ 時就是 $`P_r(y)`$ 本身），因此從頂端 1 往下追溯，會得到相同的值 $`v_d(\text{複製來源})`$。這可以對行做歸納來證明。

因此第 $`d`$ 列之前的值也一致。

(d) 由 Phyrion 的引理 2.2，$`E_N(s)`$ 的山具有所指定的高度與父項。因此第 0 層的頂端值是重構時所使用的值 1。 $`\square`$

### 3.2 階梯映射

設 $`h \ge 2`$。以 $`\pi_j[r] = \max(j - r, 0)`$ 定義 $`\pi_j \in \mathbb N^h`$。對行 $`\gamma \in \mathbb N^h`$，令 $`\hat\gamma[r] = \gamma[r] + (h - 1 - r)`$。對高度不超過 $`h`$ 的矩陣 $`X = (X_0, \ldots, X_x)`$，定義

```math
\mathrm{St}_h(X) = (\pi_0, \pi_1, \ldots, \pi_{h-2},\ \hat X_0, \ldots, \hat X_x)
```

$`X`$ 的行編號 $`i`$ 移到 $`\mathrm{St}_h(X)`$ 的行編號 $`\hat\imath = i + h - 1`$。編號 $`0, \ldots, h-2`$ 的行稱為前綴行。令 $`\mathrm{St}_1(X) = X`$。

$`R_m`$ 是 $`m`$ 列的矩陣 $`(\pi_0, \pi_1, \ldots, \pi_m)`$（此處 $`\pi_j \in \mathbb N^m`$）。

**引理 3.2（前綴行的鏈）.** 考慮最初 $`h - 1`$ 行為 $`\pi_0, \ldots, \pi_{h-2}`$、高度為 $`h`$ 的矩陣 $`M`$，以及 $`0 \le r \le h-2`$, $`1 \le j \le h-2`$。若 $`j \ge r+1`$ 則 $`p_r(M; j) = j - 1`$，若 $`j \le r`$ 則 $`p_r(M; j)`$ 未定義。因此當 $`j \gt  r`$ 時 $`\mathrm{Anc}_r(M; j) = \lbrace r, r+1, \ldots, j-1 \rbrace`$。

*證明.* 父項只由左邊的行決定。對 $`r`$ 做歸納證明。$`\pi_j[r] = j - r`$（$`j \ge r`$），且 $`\pi_{j-1}[r] = j-1-r \lt  j - r`$。由歸納假設 $`j - 1 \in \mathrm{Anc}_{r-1}(M;j)`$。在 $`j \le r`$ 時 $`\pi_j[r] = 0`$。 $`\square`$

**引理 3.3（階梯映射的鏈）.** 設 $`X`$ 為高度不超過 $`h`$ 的任意矩陣，$`S = \mathrm{St}_h(X)`$，$`J_r = \lbrace r, r+1, \ldots, h-2 \rbrace`$。對 $`X`$ 的每一行 $`i`$，以下成立。

- (i) 當 $`0 \le r \le h - 2`$ 時，若 $`p_r(X; i)`$ 有定義則 $`p_r(S; \hat\imath) = \widehat{p_r(X; i)}`$，若未定義則 $`p_r(S; \hat\imath) = h - 2`$。此外 $`\mathrm{Anc}_r(S; \hat\imath) = \widehat{\mathrm{Anc}_r(X; i)} \cup J_r`$。
- (ii) 若 $`p_{h-1}(X; i)`$ 有定義，則 $`p_{h-1}(S; \hat\imath) = \widehat{p_{h-1}(X; i)}`$。

*證明.* 對 $`r`$ 做歸納證明 (i)。父項的候選在鏈中按編號由大到小（由近到遠）的順序檢查。$`\hat X`$ 的行都在所有前綴行的右邊。在第 $`r`$ 列比較 $`\hat X`$ 的行彼此所得的結果，由於共同的加數 $`h-1-r`$ 互相抵消，與在 $`X`$ 中的比較相同。

- $`r = 0`$：若 $`X`$ 中有父項，則其像是最近的候選。若沒有，則左邊 $`\hat X`$ 之行的第 0 列的值全都不小於 $`\hat X_i[0]`$。另一方面，由於 $`\pi_{h-2}[0] = h-2 \lt  h-1 \le \hat X_i[0]`$，父項為 $`h - 2`$。
- $`1 \le r \le h-2`$：由歸納假設，鏈是在 $`\widehat{\mathrm{Anc}_{r-1}(X;i)}`$ 之後接著 $`J_{r-1} \ni h-2`$。若 $`X`$ 中有父項，則其像為父項。若沒有，則對第一個前綴行 $`h-2`$ 有 $`\pi_{h-2}[r] = h-2-r \lt  h-1-r \le \hat X_i[r]`$，因此 $`h-2`$ 為父項。

鏈的後半由引理 3.2 為 $`J_r`$。

(ii) 由 (i)，第 $`h-2`$ 列的鏈中 $`\hat X`$ 的部分在前。比較與 $`X`$ 相同，因此 $`X`$ 中父項的像就是父項。 $`\square`$

**引理 3.4（下降的路徑）.** 設 $`h \ge 2`$。令 $`X`$ 為高度不超過 $`h`$ 的非空矩陣，$`x`$ 為其最後一行，$`S = \mathrm{St}_h(X)`$。假設 $`t := m_0(X)`$ 有定義，並令 $`b = b(X)`$。對 $`z \in \mathbb N^h`$，把 $`S`$ 的最後一行替換為 $`z`$ 所得的矩陣記為 $`S\langle z \rangle`$。考慮以下集合。

```math
\mathcal Z = \lbrace z : z[r] = \hat X_x[r]\ (r \le t),\ z[r] \le \hat X_x[r]\ (r > t) \rbrace
```

對 $`z \in \mathcal Z`$，以下成立。

- (i) 若 $`r \le t`$，則 $`p_r(S\langle z \rangle; \hat x) = \widehat{p_r(X; x)}`$。
- (ii) 若 $`r \gt  t`$，則 $`p_r(S\langle z \rangle; \hat x)`$ 未定義或為前綴行。
- (iii) 若 $`m_0(S\langle z \rangle) = t`$，則對所有 $`N`$ 有 $`S\langle z \rangle[N] = \mathrm{St}_h(X[N])`$。
- (iv) 設 $`\rho := m_0(S\langle z \rangle) \gt  t`$，並令 $`j := b(S\langle z \rangle)`$。此時以 $`[0]`$ 逐一刪除 $`S\langle z \rangle[1]`$ 最右邊的行，回到原本的行數，就得到 $`S\langle z' \rangle`$。其中 $`z'[r] = z[r]`$（$`r \lt  \rho`$）、$`z'[r] = \pi_j[r]`$（$`r \ge \rho`$）。此外 $`z' \in \mathcal Z`$ 且 $`z' \lt _{\mathrm{lex}} z`$ 成立。

*證明.*
(i) 第 $`r`$ 列的父項只由第 $`0, \ldots, r`$ 列決定，而 $`z`$ 在這些列上與 $`\hat X_x`$ 相等。因此由引理 3.3 可得（若 $`r = t = h-1`$ 則使用 3.3(ii)）。

(ii) 當 $`r = t + 1`$（$`\le h-1`$，因此 $`t \le h-2`$）時，由 (i) 與引理 3.3，鏈為 $`\widehat{\mathrm{Anc}_t(X; x)} \cup J_t`$。若某個 $`\hat c`$ 滿足條件，則由 $`\hat X_c[t+1] \lt  z[t+1] \le \hat X_x[t+1]`$ 得 $`X_c[t+1] \lt  X_x[t+1]`$。這意味著在 $`X`$ 中 $`x`$ 有第 $`t+1`$ 列的父項，與 $`t`$ 的極大性矛盾。當 $`r \ge t + 2`$ 時，對 $`r`$ 做歸納。若第 $`r-1`$ 列的父項是前綴行 $`j'`$，則鏈為 $`\lbrace j' \rbrace \cup \mathrm{Anc}_{r-1}(j')`$，由引理 3.2 全部是前綴行。

(iii) 由 (i)，壞根為 $`\hat b`$。好的部分是前綴行與 $`\hat X_0, \ldots, \hat X_{b-1}`$。上升的列為 $`r \lt  t \le h - 1`$，且由引理 3.3(i)，$`\hat b \in \mathrm{Anc}_r(S\langle z\rangle; \widehat{b+\eta})`$ 與 $`b \in \mathrm{Anc}_r(X; b+\eta)`$ 等價。$`\Delta[r] = z[r] - \hat X_b[r] = X_x[r] - X_b[r]`$ 也與 $`X`$ 相同。由於 $`\hat\gamma + \nu\,(a_\eta \cdot \Delta) = \widehat{\gamma + \nu\,(a_\eta \cdot \Delta)}`$，展開的結果是在前綴行之後接上 $`X[N]`$ 的像。

(iv) 依規則，區塊 $`B_1`$ 的第一行是 $`\pi_j + \Delta`$，其中 $`\Delta[r] = z[r] - \pi_j[r]`$（$`r \lt  \rho`$）。以原本的行數截斷後，剩下好的部分、$`B_0`$ 與 $`\pi_j + \Delta`$。因此 $`z'`$ 如主張所述。

- 由於 $`\rho \gt  t`$，第 $`t`$ 列及以下不變。
- 在 $`r \gt  t`$ 時 $`z'[r] \le \max(h-2-r, 0) \le h - 1 - r \le \hat X_x[r]`$。因此 $`z' \in \mathcal Z`$。
- $`\pi_j`$ 是第 $`\rho`$ 列的父項，因此 $`z'[\rho] = \pi_j[\rho] \lt  z[\rho]`$，而在它上面的列都相等。因此 $`z' \lt _{\mathrm{lex}} z`$。

每一步都是展開 $`[1]`$ 與 $`[0]`$ 的重複，因此是 BMS 的下降。 $`\square`$

**命題 3.5（模擬）.** 設 $`h \ge 1`$，$`X`$ 為高度不超過 $`h`$ 的非空矩陣，$`N \in \mathbb N`$。此時 $`\mathrm{St}_h(X[N])`$ 可由 $`\mathrm{St}_h(X)`$ 經 1 次以上的 BMS 展開得到。

*證明.* 若 $`h = 1`$ 則顯然。設 $`h \ge 2`$。

- 若 $`m_0(X)`$ 未定義，則 $`X[N]`$ 是刪除 $`X`$ 之最後一行所得，因此 $`\mathrm{St}_h(X)[0] = \mathrm{St}_h(X[N])`$。
- 否則從 $`z_0 = \hat X_x \in \mathcal Z`$ 開始重複引理 3.4(iv)。$`z`$ 在 $`\mathbb N^h`$ 的字典序中嚴格遞減，因此在有限次後停止。停止時 $`m_0 = t`$，於是使用引理 3.4(iii)。 $`\square`$

此引理不使用「$`X`$ 是生成矩陣」這一點。第 6 節的 `check-stair-any.js` 對任意矩陣確認這一點。

### 3.3 種子等式

**引理 3.6.**

- (i) $`E_m((1,3)) = q_m`$。
- (ii) $`q_m`$ 是 one-layer。
- (iii) $`D(q_m) = R_m`$。
- (iv) $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$。此外 $`\mathrm{St}_h(\mathrm{seed}(h+1)[0])`$ 是刪除 $`R_{h+1}[0]`$ 之最後一行所得。

*證明.*
(i) 在 $`(1,3)`$ 的第 0 層，$`P_0(1) = 0`$、$`v_1(1) = 2`$，且 $`H = (0, 1)`$、$`U = (1, 2)`$。在第 1 層 $`Q(1) = 0`$ 且差為 1，因此 $`(K, d, y) = (1, 0, 0)`$、$`\ell = 1`$。第 1 層以上輸出的高度全為 0，因此第 0 層的頂端值全為 1。

在第 0 層（規則 3）$`f = 0`$、$`e = 1`$。行 $`i \ge 1`$ 有 $`\nu = i`$, $`\eta = 0`$, $`\sigma = x`$, $`\nu' = i - 1`$，且位於輪廓之上，因此 $`H'(i) = i`$，且對所有 $`r \lt  i`$ 有 $`P'_r(i) = i - 1`$。值由 $`v'_r(i) = v'_{r+1}(i) + v'_r(i-1)`$、$`v'_i(i) = 1`$ 決定。對 $`i`$ 做歸納得 $`v'_r(i) = 2^{i-r}`$，於是得到 $`v'_0(i) = 2^i`$。

(ii) 在 $`q_m`$ 的第 0 層，當 $`r \lt  i`$ 時 $`P_r(i) = i - 1`$、$`v_r(i) = 2^{i-r}`$。行 $`r+1`$ 在第 $`r+1`$ 列沒有父項（候選 $`r`$ 在第 $`r+1`$ 列沒有節點）。因此 $`H(i) = i`$、$`U(i) = 1`$。

(iii) 由 (ii) 與引理 3.1(a)，在 $`P^0_r`$ 的森林中行 $`i`$ 的深度為 $`\max(i - r, 0) = \pi_i[r]`$，第 $`m`$ 列以上的深度全為 0。

(iv) $`R_{h+1}`$ 的最後一行 $`\pi_{h+1}`$ 有 $`m_0 = h`$，壞根為 $`\pi_h`$，$`\Delta = (1, \ldots, 1, 0)`$。因此 $`R_{h+1}[m]`$ 是在 $`\pi_0, \ldots, \pi_{h-1}`$ 之後接上行 $`(h+\nu, h-1+\nu, \ldots, 1+\nu)`$（$`0 \le \nu \le m`$）所得（第 $`h`$ 列為零，因此去除）。

另一方面，$`\mathrm{seed}(h+1)[m+1] = (0^h)(1^h)\cdots((m+1)^h)`$。$`\mathrm{St}_h`$ 的像是在 $`\pi_0, \ldots, \pi_{h-2}`$ 之後接上 $`(\nu + h - 1, \ldots, \nu)`$（$`0 \le \nu \le m+1`$）所得。$`\nu = 0`$ 的行是 $`\pi_{h-1}`$，$`\nu \ge 1`$ 的行等於在上式中以 $`\nu - 1`$ 代入所得者。後半的主張也可由同樣的計算得到。 $`\square`$

### 3.4 轉移與秩的比較

**引理 3.7.** 設 $`h \ge 1`$，且 $`M`$ 由 $`R_{h+1}`$ 經有限次 BMS 展開得到。此時以下成立。

- $`u = F(M)`$ 是 one-layer，$`D(u) = M`$，並且是 $`q_{h+1}`$ 在 1-Y 中的後代。
- 對所有 $`N`$，$`E_N(u) = F(M[N])`$。

*證明.* 對路徑的長度做歸納。在起點，由引理 3.6，$`D(q_{h+1}) = R_{h+1}`$，且 $`q_{h+1}`$ 是 one-layer。若 $`M = D(u)`$ 且 $`u`$ 是 one-layer，則以下成立。

- 由 `encode_expandY`，$`M[N] = D(u)[N] = D(E^0_N(u))`$。
- 由引理 3.1(c)，$`E^0_N(u) = E_N(u)`$，且由引理 3.1(d)，它是 one-layer。
- 由 `decode_encode`，$`F(M[N]) = E_N(u)`$。 $`\square`$

**定理 A 的證明.** 固定 $`h \ge 1`$。令 $`\mathcal D_h`$ 為作為 $`\mathrm{seed}(h+1)`$ 之真後代的生成矩陣全體。其高度不超過 $`h`$。

首先，對 $`X \in \mathcal D_h`$，$`\mathrm{St}_h(X)`$ 可由 $`R_{h+1}`$ 經展開得到。從 $`\mathrm{seed}(h+1)`$ 出發之路徑的第一步以引理 3.6(iv) 處理，其餘每一步以命題 3.5 處理。因此由引理 3.7，$`F(\mathrm{St}_h(X)) \in G`$（$`q_{h+1} = E_{h+1}((1,3)) \in G`$）。

接著，對 $`\prec^+`$ 做良基歸納，證明 $`o(F(\mathrm{St}_h(X))) \ge \mathrm{rank}(X)`$。對每個 $`N`$，命題 3.5 給出從 $`\mathrm{St}_h(X)`$ 到 $`\mathrm{St}_h(X[N])`$ 的非空路徑。由引理 3.7，$`F`$ 把它轉移為 1-Y 的非空路徑。由引理 9.1(i)，每一步都非平凡，因此 $`F(\mathrm{St}_h(X[N])) \prec^+ F(\mathrm{St}_h(X))`$。因此

```math
o(F(\mathrm{St}_h(X))) \ge \sup_N \bigl(o(F(\mathrm{St}_h(X[N]))) + 1\bigr) \ge \sup_N \bigl(\mathrm{rank}(X[N]) + 1\bigr) = \mathrm{rank}(X)
```

（最後的等號由事實 1.1）。

最後，由引理 3.6 與 3.7，以下成立。

- 若 $`m \ge 1`$，則 $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[m])) = E_{m-1}(q_{h+1})`$
- 若 $`m = 0`$，則 $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[0]))`$ 是 $`q_{h+1}`$ 的前綴

兩者都是 $`q_{h+1}`$ 的真後代。因此

```math
\mathrm{rowLimit}(h) = \sup_m \bigl(\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1\bigr) \le \sup_m \bigl(o(F(\mathrm{St}_h(\mathrm{seed}(h+1)[m]))) + 1\bigr) \le o(q_{h+1})
```

成立。 $`\square`$

**注.** $`R_{h+1}`$（$`h \ge 1`$）不是 BMS 的生成矩陣。在生成矩陣上 $`\prec^+`$ 是全序（Goucher），且展開使字典序嚴格下降。$`R_{h+1}`$ 的第 1 行是 $`(1, 0, \ldots, 0)`$，第 2 行 $`\pi_2`$ 的第 1 列為 1。因此 $`R_{h+1}`$ 在字典序中小於 $`\mathrm{seed}(2) = (0,0)(1,1)`$，且高度至少為 2。若它是生成矩陣，就會是 $`\mathrm{seed}(2)`$ 的真後代，而高度必須不超過 1。上述論證只使用 BMS 展開的路徑，不使用 $`R_{h+1}`$ 在 BMS 中的秩。秩是在 1-Y 一側（$`o`$）與生成矩陣一側（$`\mathrm{rank}`$）分別量測的。

## 4. 定理 B 的證明

由於 $`Z_2 \subseteq \Pi^2_0\text{-}\mathsf{CA}_0`$（$`\mathcal L_2`$ 的部分），有 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$。

反方向，我們證明對 $`\mathcal L_2`$ 的語句 $`\theta`$ 而言，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守擴張。設 $`(\mathfrak N, \mathcal S) \models Z_2`$ 為任意 Henkin 模型。令 $`\mathcal C`$ 為以帶有來自 $`\mathfrak N \cup \mathcal S`$ 之參數的 $`\mathcal L_2`$ 公式，在 $`(\mathfrak N, \mathcal S)`$ 上可定義的 $`\mathcal S`$ 的子集全體。

確認 $`(\mathfrak N, \mathcal S, \mathcal C) \models \Pi^2_0\text{-}\mathsf{CA}_0`$。對於出現在 $`\Pi^2_0`$ 公式中的類參數 $`\mathcal X_i`$，把原子公式 $`Y \in \mathcal X_i`$ 替換為其定義公式。如此便得到不含型 2 量詞的 $`\mathcal L_2`$ 公式。

- 型 1 的概括公理由 $`Z_2`$ 的概括公理得出。
- 型 2 的概括公理，由於所得的集合族可定義，因此屬於 $`\mathcal C`$，由此得出。
- 歸納法公理在 $`(\mathfrak N, \mathcal S)`$ 中成立。

若 $`Z_2 \nvdash \theta`$，則把 $`Z_2 + \lnot\theta`$ 的模型如此擴張，得到 $`\Pi^2_0\text{-}\mathsf{CA}_0 + \lnot\theta`$ 的模型。因此 $`\Pi^2_0\text{-}\mathsf{CA}_0 \nvdash \theta`$。由於 $`\mathrm{WO}(\prec)`$ 是 $`\mathcal L_2`$ 的語句，兩個理論證明相同的 $`\mathrm{WO}(\prec)`$，從而 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。 $`\square`$

**注.**

- 把型 1 的概括公理限制為比 $`\Pi^2_0`$ 更弱之式子的版本，理論只會變弱。因此 $`k=0`$ 的答案不變。
- 若去掉下標 $`0`$，允許對 $`\mathcal L_3`$ 的所有公式使用歸納法，則上述論證不成立。如同 $`\mathsf{ACA}`$ 比 $`\mathsf{ACA}_0`$ 強，理論有可能變強。

## 5. 關於 $`k \ge 1`$

[upper.md](upper-zh-hant.md) 給出以下上界的證明概要。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

若 $`k \ge 1`$，則 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 包含 $`\Pi^2_1\text{-}\mathsf{CA}_0`$，因此 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \ge |\Pi^2_1\text{-}\mathsf{CA}_0| \gt |\text{1-Y}|`$。因此，若此概要正確，滿足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的 $`k`$ 只有 $`0`$。

概要中的引理 A'（由供給語句推導出良基性的部分）、引理 C'（在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型中構造滿足供給語句之集合的部分），以及兩者的結合，已用 Lean 檢驗。1-Y 展開的良基性使用 1y-wo-por 的 Lean 證明。

下界 $`|Z_2|`$ 與上界 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ 之間的區間很寬。以下是關於 1-Y 實際強度的推測，而非證明。

1. 本文下界的方法經由 BMS，因此不會給出超過 $`|Z_2|`$（BMS 整體的序數）的下界。超過 $`|Z_2|`$ 的路徑經由 TBMS（超限 Bashicu 矩陣系統）。Phyrion 的 [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 在 Lean 中檢查了 $`\mathrm{otp}(\mathrm{BMS}) \lt \mathrm{otp}(\mathrm{TBMS}) \lt |\text{1-Y}|`$（`TBMS.PTO.bms_tbms_oneY`）。在那裡，$`\mathrm{otp}(\mathrm{TBMS})`$ 是大於 $`\omega`$、且對良序上的運算 $`L \mapsto F(L)`$ 封閉的最小序數（$`F(L)`$ 在 $`L`$ 上構造類似 BMS 的圖式；`TBMS.PTO.least_closed`）。它也是 $`\mathsf{ACA}_0 + \lbrace \mathrm{WO}(F^n(\omega)) : n \ge 1 \rbrace`$ 的序數（`TBMS.PTO.exact_wo_pto`；理論的序數以接近第 1.4 節的形式定義）。這個理論的序數超過 $`|Z_2|`$，但其公理直接指名這些序本身。對於通常形式的理論，預期如下。$`F(L)`$ 對應於 $`Z_2 + \mathrm{WO}(L)`$，而 $`\mathrm{otp}(\mathrm{TBMS})`$ 是 $`\Pi^2_0\text{-}\mathsf{CA}_0'`$ 的序數。$`\Pi^2_0\text{-}\mathsf{CA}_0'`$ 是在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入「對每個 $`n`$，迭代 $`n`$ 次的滿足類存在」所得的理論。低一階的型中，它相當於 $`\mathsf{ACA}_0'`$：當 $`\alpha \ge \omega`$ 時，$`\mathsf{ACA}_0 + \mathrm{WO}(\alpha)`$ 的序數是大於 $`\alpha`$ 的最小 $`\varepsilon`$ 數，而對這個運算封閉、大於 $`\omega`$ 的最小序數是 $`\varepsilon_\omega = |\mathsf{ACA}_0'|`$。若這一預期正確，則 $`|Z_2| \lt |\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}|`$。上界 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \le \mathrm{otp}(\mathrm{TBMS})`$ 所缺少的步驟，是把 Goucher 的 z2_eq_bm4 中 $`|Z_2| \le \mathrm{otp}(\mathrm{BMS})`$ 的方向相對化：由 $`Z_2 + \mathrm{WO}(L)`$ 中最小元原理的推導，得到到 $`F(L)`$ 某一點之下的嵌入。這是 Goucher 的證明中把推導變為嵌入的方向（[IntrinsicZ2Ranking.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean)）。
2. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 推導出 $`Z_2`$ 之真理類的存在。這相當於 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 相對於 $`\mathsf{ACA}_0`$ 的位置（$`\psi_0(\Omega_\omega)`$ 相對於 $`\varepsilon_0`$），是從 $`|Z_2|`$ 出發的一大躍升。
3. 上界已在 Lean 中降到 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$（[upper.md](upper-zh-hant.md) 第 7 節）。$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 是 $`\mathsf{ACA}_0^+`$ 的三階類比。證明只使用長度為 $`\omega_1`$ 與 $`\omega`$ 的遞迴。既不使用選擇公理，也不使用可構造階層。Phyrion 論文的第 10 節也指出，良基性的集合論證明只使用可構造階層與真理謂詞塔。
4. 1-Y 的列編號取 $`\omega\cdot \lambda + r`$（$`\lambda`$ 為層）的形式，全都小於 $`\omega^2`$。在 BMS 中，列數達到 $`\omega`$ 時就到達 $`|Z_2|`$。自然的看法是，小於 $`\omega^2`$ 的列對應於 $`Z_2`$ 之上的反覆（真理類的有限次堆疊，以及把 $`\omega`$ 次堆疊合而為一者）。在低一階的型中，這類反覆只停留在 $`\mathsf{ACA}_0^+`$ 左右，達不到 $`\Pi^1_1\text{-}\mathsf{CA}_0`$。
5. 由第 1、3、4 項，預期 1-Y 的位置為 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$。第一個不等式是預期，第二個已在 Lean 中檢查。低一階的型中，這相當於從 $`|\mathsf{ACA}_0'| = \varepsilon_\omega`$ 到 $`|\mathsf{ACA}_0^+| = \varphi_2(\varepsilon_0)`$ 的區間。

若使用者原本想寫的是 $`\Pi^1_k`$，則由推論，對所有 $`k`$ 都有 $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$。

## 6. 電腦檢驗

全部是 `tools/` 中的 Node.js 腳本，結果在 `results/` 中。

| 腳本 | 內容 | 範圍 | 結果 |
|---|---|---|---|
| `check-engine.js` | 本文的 1-Y 實作 `oney.js` 與 Phyrion 的獨立實作 `y1/engine.js` 一致 | 長度 $`\le 7`$、值 $`\le 9`$、$`N \le 3`$ 的所有數列 | 2,391,484 件一致，不一致 0 |
| `check-onelayer.js` | 引理 3.1(c)(d) | 長度 $`\le 7`$、值 $`\le 10`$ 的 one-layer 數列 5,957 個，$`N \le 3`$ | 23,828 件，失敗 0 |
| `check-onelayer-desc.js` | 引理 3.1、$`q_m`$ 的後代為 one-layer | $`m \le 6`$、長度 $`\le 11`$、$`N \le 3`$ | 208,609 個序列、834,436 件，失敗 0 |
| `check-seeds.js` | 引理 3.6 | $`m, h \le 14`$ | 269 件，失敗 0 |
| `check-stair-any.js` | 引理 3.3、3.4（任意矩陣） | $`h=2`$：4 行、值 $`\le 3`$，$`h=3`$：4 行、值 $`\le 2`$，$`h=4`$：3 行、值 $`\le 3`$，$`h=5`$：3 行、值 $`\le 2`$ | 31,872,991 個矩陣，失敗 0 |
| `check-simulation.js` | 以生成矩陣貫通檢驗引理 3.6、命題 3.5、引理 3.7 | 見下表 | 失敗 0 |

`check-simulation.js` 對 $`\mathrm{seed}(h+1)`$ 的真後代 $`X`$（展開引數 $`\le 3`$）與 $`N \le 3`$ 確認以下各點。

- 路徑上的每個矩陣 $`M`$ 都滿足 $`D(F(M)) = M`$，且 $`F(M)`$ 是 one-layer。
- $`E_N(F(M)) = F(M[N])`$。
- 路徑的終點是 $`\mathrm{St}_h(X[N])`$。

| $`h`$ | 行數上限 | 矩陣數 | 情形 A / B / C | 失敗 |
|---|---|---|---|---|
| 1 | 10 | 283 | 129 / 154 / 0 | 0 |
| 2 | 10 | 34,348 | 2,456 / 31,892 / 0 | 0 |
| 3 | 10 | 882,253 | 20,689 / 538,949 / 322,615 | 0 |
| 4 | 8 | 234,960 | 4,246 / 106,831 / 123,883 | 0 |
| 5 | 7 | 45,866 | 659 / 14,050 / 31,157 | 0 |

$`h = 4`$ 且行數上限為 10 的執行，因 50 分鐘的時間限制而中止。到中止為止沒有失敗的輸出。

情形 A 是 $`m_0(X)`$ 未定義，B 是 $`m_0(X) \ge h-2`$，C 是 $`m_0(X) \lt  h - 2`$（經過引理 3.4(iv) 的步驟 1 次以上）。

## 7. 參考文獻

1. hzyhhzy, *proof-theoretic-ordinal-results* (bms-bounds). <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
2. A. P. Goucher, *z2_eq_bm4*. <https://github.com/apgoucher/z2_eq_bm4> (rev fd800eccc0d345f9d23dddbe86781d92c0de86b0)
3. Phyrion, *1Y-Well-Ordering-Lean*（論文 PDF、0Y-BMS-equivalence-proof.md、`y1/engine.js`）. <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
   在 ZFC 中良基性的證明：<https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
4. koteitan, *1y-wo-por*, study/05-1y-mountain.md. <https://github.com/koteitan/1y-wo-por>
5. R. Hunter, BMS 的良基性. <https://arxiv.org/abs/2307.04606>
6. MathOverflow 518288. <https://mathoverflow.net/q/518288>
7. Phyrion, *WO-PTO-Lean*（TBMS、以 WO-PTO 定義的理論的序數）. <https://github.com/Phyrion1343/WO-PTO-Lean> (rev b13ce446d7a25b6e7fe380502cfd370020b020e1)
