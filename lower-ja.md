[← Back](README-ja.md) | [Chinese (Simplified)](lower-zh-hans.md) | [Chinese (Traditional)](lower-zh-hant.md) | [English](lower.md) | [Japanese](lower-ja.md) | [Korean](lower-ko.md)

# 1-Y 数列の順序数と $`\Pi^2_k\text{-}\mathsf{CA}_0`$ — 証明

この文書は [README](README-ja.md) の主張の証明である。
[hzyhhzy の結果](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) は
$`\Pi^1_n\text{-}\mathsf{CA}_0`$ の証明論的順序数を BMS (Bashicu matrix system, BM4) の行数で表した。
本稿は BMS を 1-Y 数列に埋め込み、その結果と、$`|Z_2|`$ が BMS の順序数に等しいという Goucher の結果とを 1-Y 数列に移す。

## 0. 結論

$`q_m = (1,2,4,\ldots,2^m)`$ と書く。$`o(s)`$ は 1-Y 数列 $`s`$ の順序数 (1.2 節) である。

- **定理 A.** 各 $`h \ge 1`$ について $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$。
- **系.** 各 $`n`$ について $`|\Pi^1_n\text{-}\mathsf{CA}_0| \le o(q_{n+2}) \lt  o((1,3))`$。また $`|Z_2| \le o((1,3)) \lt  |\text{1-Y}|`$。
- 利用者からの情報では、等号 $`o((1,3)) = |Z_2|`$ も証明されている。本稿はこの等号を使わない。
- **定理 B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。
- **答.** $`k = 0`$ で $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ が成り立つ。実際は $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$ である。
- **上界 (概略).** $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$。証明の概略は [upper.md](upper-ja.md) にある。これが正しければ、$`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たすのは $`k = 0`$ だけである (5 節)。

各主張の根拠は次のとおりである。

| 主張 | 根拠 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$ | hzyhhzy の Lean 証明 `BMSBounds.pto_eq_rowLimit` |
| $`\sup_n \lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert`$ (BMS の順序数) | hzyhhzy の `iSup_pto_eq_bms`、Goucher の `Z2BM4.z2_eq_bm4` (Lean) |
| 1-Y の展開の整礎性、$`(G, \lt _{\mathrm{lex}})`$ が整列、補題 2.2, 9.1, 命題 9.3 | Phyrion の Lean 証明 |
| $`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion の Lean 証明 `decode_encode`, `encode_expandY` |
| 補題 3.1 (one-layer の 1-Y = 0-Y) | 本稿の紙の証明 + 計算機検査 |
| 補題 3.2–3.4、命題 3.5 (階段写像) | 本稿の紙の証明 + 計算機検査 |
| 補題 3.6 (種の等式)、補題 3.7 (移送) | 本稿の紙の証明 + 計算機検査 |
| 定理 A と系の組み立て | 本稿の紙の証明 |
| 定理 B | 本稿の紙の証明 (標準的なモデル論の議論) |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本稿の概略 ([upper.md](upper-ja.md))。Lean で検査済み |

本稿の部分は Lean で形式化していない。計算機検査の範囲は 6 節にある。

## 1. 定義と既存の結果

### 1.1 BMS

Goucher の参照定義 (`YesMetaZFC.BMS.expand`、[z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) の `Z2BM4/Source/Foundation/BMS/Reference.lean`) に従う。

行列 $`M`$ は列の有限列 $`(M_0, \ldots, M_x)`$ である。各列は $`\mathbb N^h`$ の元で、$`M_i[r]`$ はその第 $`r`$ 行 ($`0 \le r \lt  h`$) である。下端の全零行は無視する。行列を零行で補っても親・展開は変わらない (全零行には親がなく、その行以上に $`m_0`$ が来ないため)。

**親.** $`p_0(M; i)`$ は $`i' \lt  i`$ かつ $`M_{i'}[0] \lt  M_i[0]`$ を満たす最大の $`i'`$ である。$`\mathrm{Anc}_r(M; i)`$ は $`p_r(M; \cdot)`$ を繰り返して得る $`i`$ の真の $`r`$-祖先の集合である。$`p_{r+1}(M; i)`$ は $`i' \in \mathrm{Anc}_r(M; i)`$ かつ $`M_{i'}[r+1] \lt  M_i[r+1]`$ を満たす最大の $`i'`$ である。該当がなければ未定義とする。$`\mathrm{Anc}_{r+1}(M;i) \subseteq \mathrm{Anc}_r(M;i)`$ であり、$`p_r(M;i)`$ が未定義なら $`p_{r+1}(M;i)`$ も未定義である。

**展開.** $`x`$ を最後の列の番号とする。$`m_0(M)`$ は $`p_r(M; x)`$ が定義される最大の $`r`$ である。$`m_0(M)`$ が未定義なら $`M[N] = (M_0, \ldots, M_{x-1})`$ とする。定義されるなら $`b = b(M) = p_{m_0}(M; x)`$ を悪い根と呼ぶ。$`r \lt  m_0`$ について $`\Delta[r] = M_x[r] - M_b[r]`$ とし、$`r \ge m_0`$ では $`\Delta[r] = 0`$ とする。$`0 \le \eta \lt  x - b`$ と $`r`$ について、次の両方が成り立つとき $`a_\eta[r] = 1`$、そうでなければ $`a_\eta[r] = 0`$ とする。

- $`r \lt  m_0`$
- $`\eta = 0`$ または $`b \in \mathrm{Anc}_r(M; b+\eta)`$

$`B_\nu = (M_{b+\eta} + \nu\,(a_\eta \cdot \Delta))_{0 \le \eta \lt  x-b}`$ ($`a_\eta \cdot \Delta`$ は成分ごとの積) とし、

```math
M[N] = (M_0, \ldots, M_{b-1})\, B_0\, B_1 \cdots B_N
```

とする (下端の零行は除く)。どちらの場合も $`M[0] = (M_0, \ldots, M_{x-1})`$ である。

**生成行列と順序.** $`\mathrm{seed}(h) = (0^h)(1^h)`$ とする。生成行列は種から展開で得られる行列である。$`A' \prec^+ A`$ は、$`A`$ から自明でない展開を 1 回以上行って $`A'`$ が得られることを表す (Goucher の `GeneratedStrictDescent`)。Goucher の Lean 証明によれば、$`\prec^+`$ は生成行列の上の狭義整列順序である (`bm4WellOrdered`)。$`\mathrm{rank}(A)`$ は $`A`$ の順序型上の位置 (`Ordinal.typein`、hzyhhzy の `matrixRank`) とする。

**hzyhhzy と Goucher の結果 (Lean).**

- $`\mathrm{rowLimit}(h)`$ は高さ $`h`$ 以下の生成行列の順序型である。$`\mathrm{rowLimit}(h) = \mathrm{rank}(\mathrm{seed}(h+1)) = \sup_m (\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1)`$ が成り立つ (`rowLimit_eq_seedRank`, `rowLimit_eq_iSup_diagonal`)。
- $`\mathrm{seed}(h+1)`$ の真の子孫の高さは $`h`$ 以下である (`below_seed_iff_diagonal`, `diagonal_height`, `height_le_of_descent`)。
- $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (`pto_eq_rowLimit`)。
- $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{bm4Ordinal} = |Z_2|`$ (`iSup_pto_eq_bms`, `z2_eq_bm4`)。

**事実 1.1.** 空でない生成行列 $`A`$ について $`\mathrm{rank}(A) = \sup_N (\mathrm{rank}(A[N]) + 1)`$ である。
$`\prec^+`$ は整列順序なので、$`\mathrm{rank}(A)`$ は $`B \prec^+ A`$ を満たす $`B`$ についての $`\mathrm{rank}(B)+1`$ の上限である。そのような $`B`$ は、ある $`N`$ について $`B = A[N]`$ または $`B \prec^+ A[N]`$ を満たす ($`A`$ から $`B`$ への道の最初の一歩をとればよい)。よって等式が成り立つ。

### 1.2 1-Y 数列

Phyrion の論文 *Well-Founded Expansion and Lexicographic Well-Ordering for 1-Y* ([PDF](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/Well-Ordering%20of%20the%201-Y%20Sequence%20System.pdf)) の 2 節の定義に従う。数値関数は Lean の `OneY.Numeric.expand` である。分岐ごとの記述は [study/05-1y-mountain.md](https://github.com/koteitan/1y-wo-por/blob/main/study/05-1y-mountain.md) にある。記号は Phyrion の論文に従う。

$`\mathcal E`$ は空列と、$`s_0 = 1`$ を満たす正整数の有限列 $`s = (s_0, \ldots, s_x)`$ からなる集合である。

**山.** 第 $`\lambda`$ 層の第 $`r`$ 行の列 $`c`$ の値を $`v^{(\lambda)}_r(c)`$、親を $`P^{(\lambda)}_r(c)`$ と書く。層を省略したときは第 0 層である。

- 第 0 層の第 0 行の値は $`s`$ である。$`P_0(c)`$ は $`s_{c'} \lt  s_c`$ を満たす最大の $`c' \lt  c`$ である。
- 第 $`r+1`$ 行に列 $`c`$ の節点があるのは、$`P_r(c)`$ が定義されるときに限る。その値は $`v_{r+1}(c) = v_r(c) - v_r(P_r(c))`$ である。
- $`P_{r+1}(c)`$ は、$`c`$ の真の $`r`$-祖先 $`c'`$ のうち、第 $`r+1`$ 行に節点を持ち $`v_{r+1}(c') \lt  v_{r+1}(c)`$ を満たす最大のものである。
- $`H(c)`$ は列 $`c`$ の最も高い節点の行、$`U(c) = v_{H(c)}(c)`$ は頂上の値である。次の層の値は $`U`$ で、親の森は Phyrion の論文 2.1 節の $`Q`$ から作る。

**悪い根.** 最後の列 $`x`$ に第 0 層の第 0 行の親がなければ、展開は $`x`$ を消す。そうでなければ、第 $`K`$ 層の第 $`d`$ 行で $`x`$ の親が $`y`$ であり差が 1 であるような配置 $`(K, d, y)`$ がただ一つある。$`\ell = x - y`$ とする。

**展開 $`E_N(s)`$.** 出力の幅は $`x + N\ell`$ である。$`c \ge x`$ の列を $`c = y + \nu\ell + \eta`$ ($`\nu \ge 1`$, $`0 \le \eta \lt  \ell`$) と書き、
$`\mathrm{sh}_\nu(c') = c'`$ ($`c' \lt  y`$)、$`\mathrm{sh}_\nu(c') = c' + \nu\ell`$ ($`c' \ge y`$) とする。$`c \lt  x`$ の列は各層の高さと親を保つ。$`c \ge x`$ の列の高さ $`H'`$ と親 $`P'`$ は次の規則で決まる。

1. 層 $`\lambda \gt  K`$: 列 $`c`$ は $`y + \eta`$ の写しである。$`H'(c) = H^{(\lambda)}(y+\eta)`$、$`P'_r(c) = \mathrm{sh}_\nu(P^{(\lambda)}_r(y+\eta))`$。
2. 層 $`K`$: $`\eta \ge 1`$ なら (1) と同じである。$`\eta = 0`$ なら $`H'(c) = H^{(K)}(y)`$ とし、$`r \lt  d`$ では $`P'_r(c) = \mathrm{sh}_{\nu-1}(P^{(K)}_r(x))`$、$`r \ge d`$ では $`P'_r(c) = P^{(K)}_r(y)`$ とする。
3. 層 $`\lambda \lt  K`$ (輪郭の持ち上げ): $`f = H^{(\lambda)}(y)`$、$`e = H^{(\lambda)}(x) - f`$ とする。$`\eta \ge 1`$ なら $`\sigma = y + \eta`$, $`\nu' = \nu`$、$`\eta = 0`$ なら $`\sigma = x`$, $`\nu' = \nu - 1`$ とする。$`H^{(\lambda)}(\sigma) \ge f`$ であり、かつ $`\sigma`$ の第 $`f`$ 行の木の根が $`y`$ のとき、$`H'(c) = H^{(\lambda)}(\sigma) + \nu'e`$ とする。親は $`r \lt  f`$ で $`\mathrm{sh}_{\nu'}(P_r(\sigma))`$、$`f \le r \lt  f + \nu'e`$ で $`P_f(\sigma) + \nu'\ell`$、$`r \ge f + \nu'e`$ で $`P_{r - \nu'e}(\sigma) + \nu'\ell`$ である。それ以外の場合は $`H'(c) = H^{(\lambda)}(\sigma)`$、$`P'_r(c) = \mathrm{sh}_{\nu'}(P_r(\sigma))`$ とする。

値は最上層 (全部 1) から下へ再構成する。第 $`\lambda`$ 層の頂上の値は第 $`\lambda+1`$ 層の値であり、$`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$ ($`r \lt  H'(c)`$) である。出力は第 0 層の第 0 行である。

**Phyrion の結果 (Lean).**

- 定理 1.2: $`\prec`$ (自明でない展開) は $`\mathcal E`$ 上整礎である。$`G`$ (種 $`(1,m)`$ の子孫全体) の上の辞書式順序は狭義整列順序である。
- 補題 2.2 (正準再構成): $`E_N(s)`$ から山を作り直すと、上の規則で指定した層・高さ・親が再現される。
- 補題 9.1: (i) $`s \ne \emptyset`$ なら $`E_N(s) \lt _{\mathrm{lex}} s`$。(iii) 列の接頭辞は $`E_0`$ の繰り返しで得られる。
- 命題 9.3 と 9 節の定理 1.2(iv) の証明: $`G`$ の上で $`\lt _{\mathrm{lex}}`$ は $`\prec^+`$ に一致する。また $`E_1((1, m+1)) = (1, m)`$。

**定義.** $`|\text{1-Y}| := \mathrm{type}(G, \lt _{\mathrm{lex}})`$ とする。$`s \in G`$ について $`o(s)`$ を $`s`$ の位置 $`\mathrm{type}(\lbrace u \in G : u \lt _{\mathrm{lex}} s \rbrace)`$ とする。
命題 9.3 から、$`u \in G`$ が $`u \prec^+ s`$ を満たせば $`o(u) \lt  o(s)`$ である。さらに $`o(s) = \sup_N (o(E_N(s)) + 1)`$ が成り立つ。

### 1.3 0-Y 数列と $`D`$, $`F`$

Phyrion の [0Y-BMS-equivalence-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/0Y-BMS-equivalence-proof.md) と Lean の名前空間 `ZeroY` に従う。

**0-Y の山.** 値 $`v^0_r(c)`$ と親 $`P^0_r(c)`$ を次のように定める。

- 第 0 行は 1-Y と同じである。
- $`P^0_r(c)`$ が定義されれば $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(P^0_r(c))`$、されなければ $`v^0_{r+1}(c) = 1`$ とする。
- $`P^0_{r+1}(c)`$ は、$`P^0_r`$ を繰り返して得る $`c`$ の真の祖先の集合 $`\mathrm{Anc}^0_r(c)`$ の元 $`c'`$ のうち $`v^0_{r+1}(c') \lt  v^0_{r+1}(c)`$ を満たす最大のものである。

1-Y との違いは、0-Y ではどの列もすべての行に値を持つことである。値はすべて 1 以上である。

**$`D`$ と $`F`$.** $`D(s)`$ の列 $`c`$ は $`(\mathrm{depth}^0_0(c), \mathrm{depth}^0_1(c), \ldots)`$ である。ここで $`\mathrm{depth}^0_r(c)`$ は $`P^0_r`$ の森での $`c`$ の深さである。$`F(M)`$ は次で定める。

```math
w_h(i) = 1,\qquad w_r(i) = w_{r+1}(i) + w_r(p_r(M; i))\ \ (p_r(M;i)\text{ が未定義なら } w_r(i) = w_{r+1}(i)),\qquad F(M) = w_0 .
```

**0-Y の展開 $`E^0_N(s)`$** (Lean の `ZeroY.expandY`): $`x`$ に第 0 行の親がなければ $`x`$ を消す。そうでなければ次のようにする。

- $`d^0`$ を $`P^0_r(x)`$ が定義される最大の $`r`$、$`y^0 = P^0_{d^0}(x)`$、$`\ell = x - y^0`$ とする。
- 出力の第 $`d^0`$ 行は、列 $`0, \ldots, x-1`$ の第 $`d^0`$ 行の値に、列 $`y^0, \ldots, x-1`$ の第 $`d^0`$ 行の値の写しを $`N`$ 個つないだものである。
- $`r \lt  d^0`$ の行は $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$ (親がなければ $`v'_r(c) = v'_{r+1}(c)`$) で下へ求める。$`P'_r`$ は 1-Y の規則 2 の第 $`d^0`$ 行未満の部分と同じ式である。

**Phyrion の結果 (Lean).** すべての合法な $`s`$ について、次が成り立つ。

- $`F(D(s)) = s`$ (`decode_encode`)
- $`D(E^0_N(s)) = D(s)[N]`$ (`encode_expandY`; 標準生成性は仮定しない)

### 1.4 理論と証明論的順序数

$`\mathcal L_3`$ は数・集合 (型 1)・集合の集合 (型 2、クラスと呼ぶ) の三種の言語である。$`\Pi^2_k`$ 論理式は、型 2 の量化子が $`\forall\exists\cdots`$ ($`k`$ 個の交代ブロック) の冠頭形に並び、その後に型 2 の量化子を含まない論理式が続くものである。数と集合の量化子は自由に使える。

$`\Pi^2_k\text{-}\mathsf{CA}_0`$ の公理は次のとおりである。

- 基本算術
- 外延性
- 集合形の帰納法公理 $`\forall V\,(0 \in V \land \forall \xi\,(\xi \in V \to \xi+1 \in V) \to \forall \xi\, \xi \in V)`$
- 型 1 と型 2 の内包公理: $`\exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi)`$ と $`\exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)`$。$`\varphi`$ はパラメータ付きの $`\Pi^2_k`$ 論理式である。

$`|T|`$ は Goucher と hzyhhzy の定義 (算術的な比較論理式で与えた $`\mathbb N`$ 上の再帰的線形順序 $`\prec`$ のうち、$`T`$ が最小元原理 $`\mathrm{WO}(\prec)`$ を導くものの順序型の上限) とする。$`\mathrm{WO}(\prec)`$ は $`\mathcal L_2`$ の文である。

## 2. 主結果

**定理 A.** 各 $`h \ge 1`$ について $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$。

**系.** 各 $`n \ge 0`$ について次が成り立つ。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1) \le o(q_{n+2}) < o((1,3)),\qquad |Z_2| = \sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,3)) < o((1,4)) < |\text{1-Y}| .
```

*証明.* 等号は hzyhhzy と Goucher の結果である。$`q_{n+2} = E_{n+2}((1,3))`$ (補題 3.6) なので $`q_{n+2} \prec^+ (1,3)`$ である。また $`(1,3) = E_1((1,4)) \prec^+ (1,4)`$ である。 $`\square`$

**定理 B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$。

**答.** 定理 B と系より $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$ である。よって $`k = 0`$ をとればよい。

## 3. 定理 A の証明

### 3.1 one-layer の 1-Y 数列

**定義.** $`s \in \mathcal E`$ が one-layer であるとは、第 0 層のすべての列 $`c`$ で $`U(c) = 1`$ となることである。このとき第 1 層の値は全部 1 で、第 1 層以上に親の辺はない。

**補題 3.1.** $`s`$ を空でない one-layer な列とする。

- (a) $`r \le H(c)`$ なら $`v^0_r(c) = v_r(c)`$ であり、$`r \lt  H(c)`$ なら $`P^0_r(c) = P_r(c)`$ である。$`r \ge H(c)`$ なら $`v^0_r(c) = 1`$ であり、$`P^0_r(c)`$ は未定義である。
- (b) $`x`$ に第 0 行の親があるとき、1-Y の悪い根は $`(K, d, y) = (0, H(x) - 1, P_{H(x)-1}(x))`$ である。0-Y の展開位置も $`(d^0, y^0) = (d, y)`$ である。
- (c) $`E_N(s) = E^0_N(s)`$。
- (d) $`E_N(s)`$ は one-layer である。

*証明.* (a) $`r`$ についての帰納法による。第 0 行は両者で同じである。第 $`r`$ 行で成り立つとして、列 $`c`$ を考える。

- $`r \lt  H(c)`$ なら $`c' = P_r(c) = P^0_r(c)`$ であり、$`v^0_{r+1}(c) = v^0_r(c) - v^0_r(c') = v_{r+1}(c)`$ である。
- $`r \ge H(c)`$ なら $`P^0_r(c)`$ は未定義なので $`v^0_{r+1}(c) = 1`$ である。$`r + 1 \gt  H(c)`$ では値 1 より小さい値はないので、$`P^0_{r+1}(c)`$ も未定義である。

残るのは $`r + 1 \le H(c)`$ の列の第 $`r+1`$ 行の親である。$`c`$ の第 $`r`$ 行の祖先の鎖 $`g_1 \gt  g_2 \gt  \cdots \gt  g_\mu`$ は、帰納法の仮定から両者で同じである。$`g_1, \ldots, g_{\mu-1}`$ は第 $`r`$ 行に親を持つので、第 $`r+1`$ 行に節点を持ち、その値は両者で等しい。根 $`g_\mu`$ は 1-Y では第 $`r+1`$ 行に節点を持たず、0-Y では $`v^0_{r+1}(g_\mu) = 1`$ である。

二つの親が異なるのは、$`g_1, \ldots, g_{\mu-1}`$ のどれも条件を満たさず、かつ $`v_{r+1}(c) \gt  1`$ のときに限る。このとき 1-Y では $`c`$ に第 $`r+1`$ 行の親がないので $`H(c) = r+1`$ となり、$`v_{r+1}(c) = U(c) = 1`$ となって矛盾する。

(b) $`r + 1 \lt  H(x)`$ なら $`x`$ は第 $`r+1`$ 行に親を持つので、差 $`v_{r+1}(x)`$ は $`v_{r+1}(P_{r+1}(x)) \ge 1`$ より大きい。$`r = H(x) - 1`$ では差は $`U(x) = 1`$ である。第 1 層以上では $`x`$ に親がないので、配置はこの一つである。0-Y では (a) より、$`P^0_r(x)`$ が定義される最大の $`r`$ は $`H(x) - 1`$ である。

(c) 規則 1 により第 1 層以上の出力の高さはすべて 0 である。よって出力の第 0 層の頂上の値はすべて 1 である。$`c \lt  x`$ の列は両者とも $`s_c`$ を返す。$`c \ge x`$ について、次の三点が成り立つ。

- 第 $`d`$ 行未満では、両者の親の式は同じである (規則 2 と 1.3 節)。
- 親が定義される行は、(a) によって両者で一致する。
- 第 $`d`$ 行の値は 0-Y では $`v^0_d(\text{写しの元})`$ である。1-Y では、第 $`d`$ 行以上の親が元の列の親を $`\mathrm{sh}_\nu`$ で写したもの ($`\eta = 0`$ では $`P_r(y)`$ そのもの) なので、頂上 1 から下へたどると同じ値 $`v_d(\text{写しの元})`$ になる。これは列についての帰納法で示せる。

したがって第 $`d`$ 行未満の値も一致する。

(d) Phyrion の補題 2.2 により、$`E_N(s)`$ の山は指定した高さと親を持つ。よって第 0 層の頂上の値は、再構成で使った値 1 である。 $`\square`$

### 3.2 階段写像

$`h \ge 2`$ とする。$`\pi_j \in \mathbb N^h`$ を $`\pi_j[r] = \max(j - r, 0)`$ で定める。列 $`\gamma \in \mathbb N^h`$ について $`\hat\gamma[r] = \gamma[r] + (h - 1 - r)`$ とする。高さ $`h`$ 以下の行列 $`X = (X_0, \ldots, X_x)`$ に対して

```math
\mathrm{St}_h(X) = (\pi_0, \pi_1, \ldots, \pi_{h-2},\ \hat X_0, \ldots, \hat X_x)
```

とする。$`X`$ の列番号 $`i`$ は $`\mathrm{St}_h(X)`$ の列番号 $`\hat\imath = i + h - 1`$ に移る。番号 $`0, \ldots, h-2`$ の列を接頭列と呼ぶ。$`\mathrm{St}_1(X) = X`$ とする。

$`R_m`$ は $`m`$ 行の行列 $`(\pi_0, \pi_1, \ldots, \pi_m)`$ (ここでは $`\pi_j \in \mathbb N^m`$) である。

**補題 3.2 (接頭列の鎖).** 最初の $`h - 1`$ 列が $`\pi_0, \ldots, \pi_{h-2}`$ である高さ $`h`$ の行列 $`M`$ と、$`0 \le r \le h-2`$, $`1 \le j \le h-2`$ を考える。$`j \ge r+1`$ なら $`p_r(M; j) = j - 1`$ であり、$`j \le r`$ なら $`p_r(M; j)`$ は未定義である。よって $`j \gt  r`$ のとき $`\mathrm{Anc}_r(M; j) = \lbrace r, r+1, \ldots, j-1 \rbrace`$ である。

*証明.* 親は左の列だけで決まる。$`r`$ についての帰納法で示す。$`\pi_j[r] = j - r`$ ($`j \ge r`$) で、$`\pi_{j-1}[r] = j-1-r \lt  j - r`$ である。帰納法の仮定から $`j - 1 \in \mathrm{Anc}_{r-1}(M;j)`$ である。$`j \le r`$ では $`\pi_j[r] = 0`$ である。 $`\square`$

**補題 3.3 (階段写像の鎖).** $`X`$ を高さ $`h`$ 以下の任意の行列とし、$`S = \mathrm{St}_h(X)`$、$`J_r = \lbrace r, r+1, \ldots, h-2 \rbrace`$ とする。$`X`$ の各列 $`i`$ について次が成り立つ。

- (i) $`0 \le r \le h - 2`$ のとき、$`p_r(X; i)`$ が定義されれば $`p_r(S; \hat\imath) = \widehat{p_r(X; i)}`$ であり、未定義なら $`p_r(S; \hat\imath) = h - 2`$ である。また $`\mathrm{Anc}_r(S; \hat\imath) = \widehat{\mathrm{Anc}_r(X; i)} \cup J_r`$ である。
- (ii) $`p_{h-1}(X; i)`$ が定義されれば $`p_{h-1}(S; \hat\imath) = \widehat{p_{h-1}(X; i)}`$ である。

*証明.* (i) を $`r`$ についての帰納法で示す。親の候補は鎖の中で番号の大きい順 (近い順) に調べる。$`\hat X`$ の列はすべての接頭列より右にある。第 $`r`$ 行で $`\hat X`$ の列どうしを比べる結果は、共通の加算量 $`h-1-r`$ が打ち消し合うので、$`X`$ での比較と同じである。

- $`r = 0`$: $`X`$ に親があれば、その像が最も近い候補である。なければ、左の $`\hat X`$ の列の第 0 行の値はすべて $`\hat X_i[0]`$ 以上である。一方、$`\pi_{h-2}[0] = h-2 \lt  h-1 \le \hat X_i[0]`$ なので、親は $`h - 2`$ である。
- $`1 \le r \le h-2`$: 帰納法の仮定から、鎖は $`\widehat{\mathrm{Anc}_{r-1}(X;i)}`$ の後に $`J_{r-1} \ni h-2`$ が続く。$`X`$ に親があればその像が親である。なければ、最初の接頭列 $`h-2`$ について $`\pi_{h-2}[r] = h-2-r \lt  h-1-r \le \hat X_i[r]`$ なので、$`h-2`$ が親である。

鎖の後半は補題 3.2 から $`J_r`$ である。

(ii) 第 $`h-2`$ 行の鎖は (i) から $`\hat X`$ の部分が先に来る。比較は $`X`$ と同じなので、$`X`$ の親の像が親になる。 $`\square`$

**補題 3.4 (降下の道).** $`h \ge 2`$ とする。$`X`$ を高さ $`h`$ 以下の空でない行列、$`x`$ をその最後の列、$`S = \mathrm{St}_h(X)`$ とする。$`t := m_0(X)`$ が定義されるとし、$`b = b(X)`$ とおく。$`z \in \mathbb N^h`$ について、$`S`$ の最後の列を $`z`$ で置き換えた行列を $`S\langle z \rangle`$ と書く。次の集合を考える。

```math
\mathcal Z = \lbrace z : z[r] = \hat X_x[r]\ (r \le t),\ z[r] \le \hat X_x[r]\ (r > t) \rbrace
```

$`z \in \mathcal Z`$ について次が成り立つ。

- (i) $`r \le t`$ なら $`p_r(S\langle z \rangle; \hat x) = \widehat{p_r(X; x)}`$。
- (ii) $`r \gt  t`$ なら、$`p_r(S\langle z \rangle; \hat x)`$ は未定義であるか接頭列である。
- (iii) $`m_0(S\langle z \rangle) = t`$ なら、すべての $`N`$ について $`S\langle z \rangle[N] = \mathrm{St}_h(X[N])`$。
- (iv) $`\rho := m_0(S\langle z \rangle) \gt  t`$ とし、$`j := b(S\langle z \rangle)`$ とおく。このとき $`S\langle z \rangle[1]`$ の右端の列を $`[0]`$ で消していき、もとの列数に戻すと $`S\langle z' \rangle`$ になる。ここで $`z'[r] = z[r]`$ ($`r \lt  \rho`$)、$`z'[r] = \pi_j[r]`$ ($`r \ge \rho`$) である。さらに $`z' \in \mathcal Z`$ かつ $`z' \lt _{\mathrm{lex}} z`$ が成り立つ。

*証明.*
(i) 第 $`r`$ 行の親は第 $`0, \ldots, r`$ 行だけで決まり、$`z`$ はそこで $`\hat X_x`$ と等しい。よって補題 3.3 から従う ($`r = t = h-1`$ なら 3.3(ii) を使う)。

(ii) $`r = t + 1`$ ($`\le h-1`$、よって $`t \le h-2`$) のとき、鎖は (i) と補題 3.3 から $`\widehat{\mathrm{Anc}_t(X; x)} \cup J_t`$ である。ある $`\hat c`$ が条件を満たすとすると、$`\hat X_c[t+1] \lt  z[t+1] \le \hat X_x[t+1]`$ より $`X_c[t+1] \lt  X_x[t+1]`$ となる。これは $`X`$ で $`x`$ が第 $`t+1`$ 行の親を持つことを意味し、$`t`$ の最大性に反する。$`r \ge t + 2`$ のときは $`r`$ についての帰納法による。第 $`r-1`$ 行の親が接頭列 $`j'`$ なら、鎖は $`\lbrace j' \rbrace \cup \mathrm{Anc}_{r-1}(j')`$ で、補題 3.2 からすべて接頭列である。

(iii) 悪い根は (i) から $`\hat b`$ である。良い部分は接頭列と $`\hat X_0, \ldots, \hat X_{b-1}`$ である。上がる行は $`r \lt  t \le h - 1`$ で、$`\hat b \in \mathrm{Anc}_r(S\langle z\rangle; \widehat{b+\eta})`$ であることは補題 3.3(i) から $`b \in \mathrm{Anc}_r(X; b+\eta)`$ と同値である。$`\Delta[r] = z[r] - \hat X_b[r] = X_x[r] - X_b[r]`$ も $`X`$ と同じである。$`\hat\gamma + \nu\,(a_\eta \cdot \Delta) = \widehat{\gamma + \nu\,(a_\eta \cdot \Delta)}`$ なので、展開の結果は接頭列に $`X[N]`$ の像をつないだものになる。

(iv) 規則により、ブロック $`B_1`$ の最初の列は $`\pi_j + \Delta`$ で、$`\Delta[r] = z[r] - \pi_j[r]`$ ($`r \lt  \rho`$) である。もとの列数で切ると、良い部分と $`B_0`$ と $`\pi_j + \Delta`$ が残る。よって $`z'`$ は主張のとおりである。

- $`\rho \gt  t`$ なので第 $`t`$ 行以下は変わらない。
- $`r \gt  t`$ では $`z'[r] \le \max(h-2-r, 0) \le h - 1 - r \le \hat X_x[r]`$ である。よって $`z' \in \mathcal Z`$。
- $`\pi_j`$ は第 $`\rho`$ 行の親なので $`z'[\rho] = \pi_j[\rho] \lt  z[\rho]`$ であり、それより上の行は等しい。よって $`z' \lt _{\mathrm{lex}} z`$。

各段は展開 $`[1]`$ と $`[0]`$ の繰り返しなので、BMS の降下である。 $`\square`$

**命題 3.5 (模倣).** $`h \ge 1`$ とし、$`X`$ を高さ $`h`$ 以下の空でない行列、$`N \in \mathbb N`$ とする。このとき $`\mathrm{St}_h(X[N])`$ は、$`\mathrm{St}_h(X)`$ から 1 回以上の BMS の展開で得られる。

*証明.* $`h = 1`$ なら自明である。$`h \ge 2`$ とする。

- $`m_0(X)`$ が未定義なら、$`X[N]`$ は $`X`$ の最後の列を消したものなので、$`\mathrm{St}_h(X)[0] = \mathrm{St}_h(X[N])`$ である。
- そうでなければ $`z_0 = \hat X_x \in \mathcal Z`$ から補題 3.4(iv) を繰り返す。$`z`$ は $`\mathbb N^h`$ の辞書式順序で真に減るので、有限回で止まる。止まったところで $`m_0 = t`$ となり、補題 3.4(iii) を使う。 $`\square`$

この補題は $`X`$ が生成行列であることを使わない。6 節の `check-stair-any.js` は任意の行列でこれを確かめる。

### 3.3 種の等式

**補題 3.6.**

- (i) $`E_m((1,3)) = q_m`$。
- (ii) $`q_m`$ は one-layer である。
- (iii) $`D(q_m) = R_m`$。
- (iv) $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$。また $`\mathrm{St}_h(\mathrm{seed}(h+1)[0])`$ は $`R_{h+1}[0]`$ の最後の列を消したものである。

*証明.*
(i) $`(1,3)`$ の第 0 層では $`P_0(1) = 0`$、$`v_1(1) = 2`$ で、$`H = (0, 1)`$、$`U = (1, 2)`$ である。第 1 層では $`Q(1) = 0`$ で差が 1 なので、$`(K, d, y) = (1, 0, 0)`$、$`\ell = 1`$ である。第 1 層以上の出力の高さはすべて 0 なので、第 0 層の頂上の値はすべて 1 である。

第 0 層 (規則 3) では $`f = 0`$、$`e = 1`$ である。列 $`i \ge 1`$ は $`\nu = i`$, $`\eta = 0`$, $`\sigma = x`$, $`\nu' = i - 1`$ で輪郭の上にあるので、$`H'(i) = i`$、すべての $`r \lt  i`$ で $`P'_r(i) = i - 1`$ となる。値は $`v'_r(i) = v'_{r+1}(i) + v'_r(i-1)`$、$`v'_i(i) = 1`$ で決まる。$`i`$ についての帰納法で $`v'_r(i) = 2^{i-r}`$ となり、$`v'_0(i) = 2^i`$ を得る。

(ii) $`q_m`$ の第 0 層では $`r \lt  i`$ のとき $`P_r(i) = i - 1`$、$`v_r(i) = 2^{i-r}`$ である。列 $`r+1`$ は第 $`r+1`$ 行に親を持たない (候補の $`r`$ は第 $`r+1`$ 行に節点を持たない)。よって $`H(i) = i`$、$`U(i) = 1`$ である。

(iii) (ii) と補題 3.1(a) から、$`P^0_r`$ の森で列 $`i`$ の深さは $`\max(i - r, 0) = \pi_i[r]`$ であり、第 $`m`$ 行以上の深さはすべて 0 である。

(iv) $`R_{h+1}`$ の最後の列 $`\pi_{h+1}`$ は $`m_0 = h`$ で、悪い根は $`\pi_h`$、$`\Delta = (1, \ldots, 1, 0)`$ である。よって $`R_{h+1}[m]`$ は $`\pi_0, \ldots, \pi_{h-1}`$ に列 $`(h+\nu, h-1+\nu, \ldots, 1+\nu)`$ ($`0 \le \nu \le m`$) を続けたもの (第 $`h`$ 行は零なので除く) になる。

一方、$`\mathrm{seed}(h+1)[m+1] = (0^h)(1^h)\cdots((m+1)^h)`$ である。$`\mathrm{St}_h`$ の像は $`\pi_0, \ldots, \pi_{h-2}`$ に $`(\nu + h - 1, \ldots, \nu)`$ ($`0 \le \nu \le m+1`$) を続けたものである。$`\nu = 0`$ の列は $`\pi_{h-1}`$ であり、$`\nu \ge 1`$ の列は上の式で $`\nu - 1`$ としたものに等しい。後半の主張も同じ計算で得られる。 $`\square`$

### 3.4 移送と順位の比較

**補題 3.7.** $`h \ge 1`$ とし、$`M`$ が $`R_{h+1}`$ から有限回の BMS の展開で得られるとする。このとき次が成り立つ。

- $`u = F(M)`$ は one-layer で、$`D(u) = M`$ であり、$`q_{h+1}`$ の 1-Y の子孫である。
- すべての $`N`$ について $`E_N(u) = F(M[N])`$。

*証明.* 道の長さについての帰納法による。出発点では、補題 3.6 より $`D(q_{h+1}) = R_{h+1}`$ で、$`q_{h+1}`$ は one-layer である。$`M = D(u)`$ で $`u`$ が one-layer なら、次が成り立つ。

- `encode_expandY` より $`M[N] = D(u)[N] = D(E^0_N(u))`$。
- 補題 3.1(c) より $`E^0_N(u) = E_N(u)`$ で、補題 3.1(d) よりこれは one-layer である。
- `decode_encode` より $`F(M[N]) = E_N(u)`$。 $`\square`$

**定理 A の証明.** $`h \ge 1`$ を固定する。$`\mathcal D_h`$ を $`\mathrm{seed}(h+1)`$ の真の子孫である生成行列の全体とする。その高さは $`h`$ 以下である。

まず $`X \in \mathcal D_h`$ について、$`\mathrm{St}_h(X)`$ は $`R_{h+1}`$ から展開で得られる。$`\mathrm{seed}(h+1)`$ からの道の最初の一歩は補題 3.6(iv) で扱い、残りの一歩ずつは命題 3.5 で扱う。よって補題 3.7 から $`F(\mathrm{St}_h(X)) \in G`$ である ($`q_{h+1} = E_{h+1}((1,3)) \in G`$)。

次に、$`\prec^+`$ についての整礎帰納法で $`o(F(\mathrm{St}_h(X))) \ge \mathrm{rank}(X)`$ を示す。各 $`N`$ について、命題 3.5 は $`\mathrm{St}_h(X)`$ から $`\mathrm{St}_h(X[N])`$ への空でない道を与える。補題 3.7 によって、$`F`$ はそれを 1-Y の空でない道に移す。補題 9.1(i) から各一歩は自明でないので、$`F(\mathrm{St}_h(X[N])) \prec^+ F(\mathrm{St}_h(X))`$ である。よって

```math
o(F(\mathrm{St}_h(X))) \ge \sup_N \bigl(o(F(\mathrm{St}_h(X[N]))) + 1\bigr) \ge \sup_N \bigl(\mathrm{rank}(X[N]) + 1\bigr) = \mathrm{rank}(X)
```

である (最後の等号は事実 1.1)。

最後に、補題 3.6 と 3.7 から次が成り立つ。

- $`m \ge 1`$ なら $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[m])) = E_{m-1}(q_{h+1})`$
- $`m = 0`$ なら $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[0]))`$ は $`q_{h+1}`$ の接頭辞

いずれも $`q_{h+1}`$ の真の子孫である。よって

```math
\mathrm{rowLimit}(h) = \sup_m \bigl(\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1\bigr) \le \sup_m \bigl(o(F(\mathrm{St}_h(\mathrm{seed}(h+1)[m]))) + 1\bigr) \le o(q_{h+1})
```

を得る。 $`\square`$

**注.** $`R_{h+1}`$ ($`h \ge 1`$) は BMS の生成行列ではない。生成行列の上では $`\prec^+`$ は全順序であり (Goucher)、展開は辞書式順序を真に下げる。$`R_{h+1}`$ の第 1 列は $`(1, 0, \ldots, 0)`$ で、第 2 列 $`\pi_2`$ の第 1 行は 1 である。よって $`R_{h+1}`$ は辞書式順序で $`\mathrm{seed}(2) = (0,0)(1,1)`$ より小さく、高さは 2 以上である。もし生成行列なら $`\mathrm{seed}(2)`$ の真の子孫になり、高さは 1 以下でなければならない。上の議論は BMS の展開の道だけを使い、$`R_{h+1}`$ の BMS での順位は使わない。順位は 1-Y の側 ($`o`$) と生成行列の側 ($`\mathrm{rank}`$) で別々に測っている。

## 4. 定理 B の証明

$`Z_2 \subseteq \Pi^2_0\text{-}\mathsf{CA}_0`$ ($`\mathcal L_2`$ の部分) なので $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$ である。

逆向きには、$`\Pi^2_0\text{-}\mathsf{CA}_0`$ が $`\mathcal L_2`$ の文 $`\theta`$ について $`Z_2`$ の保存拡大であることを示す。$`(\mathfrak N, \mathcal S) \models Z_2`$ を任意のヘンキンモデルとする。$`\mathcal C`$ を、$`\mathfrak N \cup \mathcal S`$ からのパラメータ付きの $`\mathcal L_2`$ 論理式で $`(\mathfrak N, \mathcal S)`$ 上定義できる $`\mathcal S`$ の部分集合全体とする。

$`(\mathfrak N, \mathcal S, \mathcal C) \models \Pi^2_0\text{-}\mathsf{CA}_0`$ を確かめる。$`\Pi^2_0`$ 論理式に現れるクラスのパラメータ $`\mathcal X_i`$ について、原子式 $`Y \in \mathcal X_i`$ をその定義式で置き換える。すると型 2 の量化子を含まない $`\mathcal L_2`$ 論理式になる。

- 型 1 の内包公理は $`Z_2`$ の内包公理から従う。
- 型 2 の内包公理は、得られた集合族が定義可能なので $`\mathcal C`$ に属することから従う。
- 帰納法公理は $`(\mathfrak N, \mathcal S)`$ で成り立つ。

$`Z_2 \nvdash \theta`$ なら、$`Z_2 + \lnot\theta`$ のモデルをこのように拡張して $`\Pi^2_0\text{-}\mathsf{CA}_0 + \lnot\theta`$ のモデルを得る。よって $`\Pi^2_0\text{-}\mathsf{CA}_0 \nvdash \theta`$ である。$`\mathrm{WO}(\prec)`$ は $`\mathcal L_2`$ の文なので、二つの理論は同じ $`\mathrm{WO}(\prec)`$ を証明し、$`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$ となる。 $`\square`$

**注.**

- 型 1 の内包公理を $`\Pi^2_0`$ より弱い式に制限した版では、理論は弱くなるだけである。よって $`k=0`$ の答は変わらない。
- 添字 $`0`$ を外して $`\mathcal L_3`$ の全論理式に帰納法を許すと、上の議論は通らない。$`\mathsf{ACA}`$ が $`\mathsf{ACA}_0`$ より強いのと同様に、強くなる可能性がある。

## 5. $`k \ge 1`$ について

[upper.md](upper-ja.md) は次の上界の証明の概略を与える。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

$`k \ge 1`$ なら $`\Pi^2_k\text{-}\mathsf{CA}_0`$ は $`\Pi^2_1\text{-}\mathsf{CA}_0`$ を含むので、$`|\Pi^2_k\text{-}\mathsf{CA}_0| \ge |\Pi^2_1\text{-}\mathsf{CA}_0| \gt |\text{1-Y}|`$ である。よって、この概略が正しければ、$`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たす $`k`$ は $`0`$ だけである。

概略のうち、補題 A' (供給文から整礎性を導く部分)、補題 C' ($`\Pi^2_1\text{-}\mathsf{CA}_0`$ のモデルで供給文を満たす集合を作る部分)、それらの結合は Lean で検査した。1-Y の展開の整礎性は 1y-wo-por の Lean の証明を使う。

下界 $`|Z_2|`$ と上界 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ の間は広い。以下は 1-Y の実際の強さについての見込みであって、証明ではない。

1. 本稿の下界の方法は BMS を経由するので、$`|Z_2|`$ (BMS 全体の順序数) を超える下界を与えない。$`|Z_2|`$ を超える道は TBMS (超限 Bashicu 行列系) を経由する。Phyrion の [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) は $`\mathrm{otp}(\mathrm{BMS}) \lt \mathrm{otp}(\mathrm{TBMS}) \lt |\text{1-Y}|`$ を Lean で検査している (`TBMS.PTO.bms_tbms_oneY`)。そこでは $`\mathrm{otp}(\mathrm{TBMS})`$ は、整列順序の上の操作 $`L \mapsto F(L)`$ で閉じた、$`\omega`$ より大きい最小の順序数である ($`F(L)`$ は $`L`$ の上に BMS のような図式を作る。`TBMS.PTO.least_closed`)。これは $`\mathsf{ACA}_0 + \lbrace \mathrm{WO}(F^n(\omega)) : n \ge 1 \rbrace`$ の順序数でもある (`TBMS.PTO.exact_wo_pto`。理論の順序数は 1.4 節に近い形で定義されている)。この理論の順序数は $`|Z_2|`$ を超えるが、その公理は順序そのものを名指ししている。通常の形の理論については、次が見込まれる。$`F(L)`$ は $`Z_2 + \mathrm{WO}(L)`$ に対応し、$`\mathrm{otp}(\mathrm{TBMS})`$ は $`\Pi^2_0\text{-}\mathsf{CA}_0'`$ の順序数である。$`\Pi^2_0\text{-}\mathsf{CA}_0'`$ は、$`\Pi^2_0\text{-}\mathsf{CA}_0`$ に「各 $`n`$ について、$`n`$ 回重ねた充足クラスが存在する」を加えた理論である。一つ下の型ではこれは $`\mathsf{ACA}_0'`$ にあたる。$`\alpha \ge \omega`$ のとき $`\mathsf{ACA}_0 + \mathrm{WO}(\alpha)`$ の順序数は $`\alpha`$ より大きい最小の $`\varepsilon`$ 数で、この操作で閉じた $`\omega`$ より大きい最小の順序数は $`\varepsilon_\omega = |\mathsf{ACA}_0'|`$ である。この見込みが正しければ $`|Z_2| \lt |\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}|`$ である。上界 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \le \mathrm{otp}(\mathrm{TBMS})`$ に欠けている段は、Goucher の z2_eq_bm4 の $`|Z_2| \le \mathrm{otp}(\mathrm{BMS})`$ の向きの相対化である。つまり、$`Z_2 + \mathrm{WO}(L)`$ での最小元原理の導出から、$`F(L)`$ のある点より下への埋め込みを得ることである。これは Goucher の証明のうち、導出を埋め込みに変える向きである ([IntrinsicZ2Ranking.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean))。
2. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ は $`Z_2`$ の真理クラスの存在を導く。これは $`\mathsf{ACA}_0`$ に対する $`\Pi^1_1\text{-}\mathsf{CA}_0`$ の位置 ($`\varepsilon_0`$ に対する $`\psi_0(\Omega_\omega)`$) に当たり、$`|Z_2|`$ からの大きな飛躍である。
3. 上界は Lean で $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$ まで下がった ([upper.md](upper-ja.md) 7 節)。$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ は $`\mathsf{ACA}_0^+`$ の 3 階の類似である。証明が使う再帰は、長さ $`\omega_1`$ と $`\omega`$ のものだけである。選択公理も構成可能階層も使わない。Phyrion の論文 10 節も、整礎性の集合論的証明が構成可能階層と真理述語の塔だけを使うと述べる。
4. 1-Y の行の番号は $`\omega\cdot \lambda + r`$ ($`\lambda`$ は層) の形をとり、すべて $`\omega^2`$ 未満である。BMS では行の数が $`\omega`$ に達したところで $`|Z_2|`$ になる。$`\omega^2`$ 未満の行は、$`Z_2`$ の上の反復 (真理クラスの有限回の積み重ねとそれを $`\omega`$ 回まとめたもの) に当たると見るのが自然である。一つ下の型ではこの種の反復は $`\mathsf{ACA}_0^+`$ 程度にとどまり、$`\Pi^1_1\text{-}\mathsf{CA}_0`$ に届かない。
5. 1、3、4 から、1-Y の位置は $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$ と見込まれる。最初の不等式は見込みで、二つ目は Lean で検査済みである。一つ下の型では、これは $`|\mathsf{ACA}_0'| = \varepsilon_\omega`$ から $`|\mathsf{ACA}_0^+| = \varphi_2(\varepsilon_0)`$ までの区間にあたる。

利用者が $`\Pi^1_k`$ のつもりで書いた場合は、系からすべての $`k`$ で $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$ が成り立つ。

## 6. 計算機検査

すべて `tools/` の Node.js スクリプトで、結果は `results/` にある。

| スクリプト | 内容 | 範囲 | 結果 |
|---|---|---|---|
| `check-engine.js` | 本稿の 1-Y 実装 `oney.js` と Phyrion の独立実装 `y1/engine.js` の一致 | 長さ $`\le 7`$、値 $`\le 9`$、$`N \le 3`$ の全数列 | 2,391,484 件一致、不一致 0 |
| `check-onelayer.js` | 補題 3.1(c)(d) | 長さ $`\le 7`$、値 $`\le 10`$ の one-layer 数列 5,957 個、$`N \le 3`$ | 23,828 件、失敗 0 |
| `check-onelayer-desc.js` | 補題 3.1、$`q_m`$ の子孫が one-layer | $`m \le 6`$、長さ $`\le 11`$、$`N \le 3`$ | 208,609 列・834,436 件、失敗 0 |
| `check-seeds.js` | 補題 3.6 | $`m, h \le 14`$ | 269 件、失敗 0 |
| `check-stair-any.js` | 補題 3.3、3.4 (任意の行列) | $`h=2`$: 4 列・値 $`\le 3`$、$`h=3`$: 4 列・値 $`\le 2`$、$`h=4`$: 3 列・値 $`\le 3`$、$`h=5`$: 3 列・値 $`\le 2`$ | 31,872,991 行列、失敗 0 |
| `check-simulation.js` | 補題 3.6、命題 3.5、補題 3.7 を生成行列で通しで検査 | 下の表 | 失敗 0 |

`check-simulation.js` は、$`\mathrm{seed}(h+1)`$ の真の子孫 $`X`$ (展開の引数 $`\le 3`$) と $`N \le 3`$ について次を確かめる。

- 道の各行列 $`M`$ で $`D(F(M)) = M`$ かつ $`F(M)`$ が one-layer である。
- $`E_N(F(M)) = F(M[N])`$ である。
- 道の終点が $`\mathrm{St}_h(X[N])`$ である。

| $`h`$ | 列数の上限 | 行列の数 | 場合 A / B / C | 失敗 |
|---|---|---|---|---|
| 1 | 10 | 283 | 129 / 154 / 0 | 0 |
| 2 | 10 | 34,348 | 2,456 / 31,892 / 0 | 0 |
| 3 | 10 | 882,253 | 20,689 / 538,949 / 322,615 | 0 |
| 4 | 8 | 234,960 | 4,246 / 106,831 / 123,883 | 0 |
| 5 | 7 | 45,866 | 659 / 14,050 / 31,157 | 0 |

$`h = 4`$ で列数の上限 10 の実行は 50 分の制限で打ち切った。打ち切りまでに失敗の出力はなかった。

場合 A は $`m_0(X)`$ が未定義、B は $`m_0(X) \ge h-2`$、C は $`m_0(X) \lt  h - 2`$ (補題 3.4(iv) の段を 1 回以上通る) である。

## 7. 参考文献

1. hzyhhzy, *proof-theoretic-ordinal-results* (bms-bounds). <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
2. A. P. Goucher, *z2_eq_bm4*. <https://github.com/apgoucher/z2_eq_bm4> (rev fd800eccc0d345f9d23dddbe86781d92c0de86b0)
3. Phyrion, *1Y-Well-Ordering-Lean* (論文 PDF、0Y-BMS-equivalence-proof.md、`y1/engine.js`). <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
   ZFC での整礎性の証明: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
4. koteitan, *1y-wo-por*, study/05-1y-mountain.md. <https://github.com/koteitan/1y-wo-por>
5. R. Hunter, BMS の整礎性. <https://arxiv.org/abs/2307.04606>
6. MathOverflow 518288. <https://mathoverflow.net/q/518288>
7. Phyrion, *WO-PTO-Lean* (TBMS、WO-PTO による理論の順序数). <https://github.com/Phyrion1343/WO-PTO-Lean> (rev b13ce446d7a25b6e7fe380502cfd370020b020e1)
