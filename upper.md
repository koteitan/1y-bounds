# 1-Y の上界: $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ (証明の概略)

[lower.md](lower.md) の下界と合わせると次の不等式になる。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

$`|\Pi^x_y\text{-}\mathsf{CA}_0|`$ の形の上界としては $`x = 2`$, $`y = 1`$ をとれる。$`y = 0`$ は下界である。よって $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たす最大の $`k`$ は $`0`$ である。

**状態.** 本稿の上界は証明の概略であり、検査していない。次の二つに依存する。

- Phyrion の ZFC 証明 [1y-zfc-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md)。これは紙の証明で、一階 ZFC の導出への移行は機械検査されていないと Phyrion 自身が書いている。1-Y の整礎性の Lean 証明は Lean の型理論で行われており、強さの上界には使えない。
- その ZFC 証明を $`\Pi^2_1\text{-}\mathsf{CA}_0`$ に移す本稿の概略 (3–5 節)。

Phyrion は $`Z_3`$ での上界を未確定としている ([1y-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-well-ordering-proof.md) 冒頭)。本稿の概略が正しければ、それより強い上界になる。

記号は Phyrion のノートに従う。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ と $`|T|`$ の定義は [lower.md の 1.4 節](lower.md#14-理論と証明論的順序数) のとおりである。

## 1. Phyrion の ZFC 証明の構成

**塔.** $`a \le \kappa`$ について、$`\omega \times (a+1)`$ を $`(j,\xi) \prec (k,\eta) \iff j \lt k \lor (j = k \land \xi \lt \eta)`$ で順序づける。段階 $`(k,\eta)`$ の構造 $`M^a_{k,\eta}`$ は、$`L_a`$ に次の述語を加えたものである。

- 同じ層の $`\xi \lt \eta`$ の真理述語 (名前付き)
- 下の層 $`j \lt k`$ の真理述語 (添字 $`\xi \lt a`$ を変数にとる対角述語)

段階の値は $`M^a_{k,\eta}`$ の完全な充足関係である。

**関係.** $`\eta \le a \lt b`$ について、$`R(k,\eta,a,b)`$ は包含 $`M^a_{k,\eta} \to M^b_{k,\eta}`$ が $`\Sigma_1`$ 論理式の真偽を保つことである。$`\mathrm{Adequate}(a)`$ は、$`\omega \lt a`$ かつ $`a`$ が極限順序数で、すべての $`k \in \omega`$, $`\eta \le a`$ について $`M^a_{k,\eta}`$ がその言語の Separation と Collection をすべて満たすことである。

証明は次の四段からなる。

- **(P1) 初期供給 (Phyrion の 4 節).** $`\kappa = \omega_1`$, $`U = L_\kappa`$ とし、$`W`$ を $`L_\kappa`$ 上の塔 (すべての $`k`$ と $`\xi \lt \kappa`$) の和とする。$`\mathcal A = (U, \in, W)`$ は Separation と Collection を満たす。$`C = \lbrace \alpha \lt \kappa : \mathcal A{\upharpoonright}L_\alpha \prec \mathcal A \rbrace`$ とおくと、$`\alpha \in C`$ なら $`\mathrm{Adequate}(\alpha)`$ であり、$`\alpha \lt \beta`$ がともに $`C`$ に属すれば $`R(k,\eta,\alpha,\beta)`$ が成り立つ。
- **(P2)** $`C`$ から $`\alpha_0 \lt \alpha_1 \lt \cdots`$ をとり、$`\rho = \sup_n (\alpha_n + 1)`$ とおく。
- **(P3) 有限反射と複写 (5, 6 節).** ラベルが $`\rho`$ 未満の範囲で、$`\mathrm{Adequate}`$ と $`R`$ だけを使う。
- **(P4) 7, 8 節.** $`\mu : \mathcal E \to \rho`$ を最小の末ラベルで定め、$`\mu(E_N(s)) \lt \mu(s)`$ と、$`\mu`$ が $`(G, \lt_{\mathrm{lex}})`$ から $`\rho`$ への順序埋め込みであることを示す。

**観察.** (P2) の後は、可算な構造 ($`L_\rho`$ と $`\beta \lt \rho`$ 上の塔) しか読まない。強さが要るのは (P1) だけである。

## 2. 供給文と弱い理論での後半

**定義.** 供給文 $`\mathsf S`$ は次の主張である。

> ある実数が、可算順序数 $`\rho`$、$`L_\rho`$、各 $`\beta \lt \rho`$ 上の塔、および $`\sup = \rho`$ の増加列 $`(\alpha_n)`$ を符号化する。さらに、すべての $`n \lt m`$、$`k`$、$`\eta \le \alpha_n`$ について $`\mathrm{Adequate}(\alpha_n)`$ と $`R(k,\eta,\alpha_n,\alpha_m)`$ が成り立つ。

符号の整礎性は $`\Pi^1_1`$ で、残りは符号について算術的である。よって $`\mathsf S`$ は $`\Sigma^1_2`$ 文である。

**補題 A.** $`\mathsf{ATR}_0 + \mathsf S`$ は、$`(G, \lt_{\mathrm{lex}})`$ の再帰的な表示の整礎性 $`\mathrm{WO}`$ を証明する。

*概略.* (P3), (P4) は符号だけを読む。

- $`\mathrm{Adequate}`$, $`R`$ と 5 節の内部証書は、符号についての算術的な主張である。
- 6 節の複写は有限の組合せ論である。
- $`B_s`$ は符号について算術的なので、$`\mu(s) = \min B_s`$ は $`\mathsf{ACA}_0`$ で定まる。
- 8 節の「$`G`$ 上で $`\lt_{\mathrm{lex}} = \prec^+`$」は $`\mu`$ の値についての帰納法で示せる。これは $`\rho`$ に沿った算術的な超限帰納法である。

$`G`$ は帰納的可算なので、その数え上げ $`g_0, g_1, \ldots`$ で $`i \lhd j \iff g_i \lt_{\mathrm{lex}} g_j`$ とすれば再帰的な表示が得られる。 $`\square`$

$`T \supseteq \mathsf{ATR}_0`$ が $`\mathsf S`$ を証明すれば、$`T`$ は $`\mathrm{WO}`$ とそれに 1 を足した順序の整礎性も証明する。よって $`|\text{1-Y}| \lt |T|`$ となる。

## 3. 第三階の ATR

**補題 B.** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ で次が成り立つ。$`\Lambda`$ をクラス上の整列順序 (たとえば $`\omega \times \omega_1`$、順序数は WO 符号で表す) とし、$`\mathcal B`$ を実数の符号で与えたクラス構造とする。このとき、各段階で直前までの述語を加えた構造の完全な充足クラスをとる階層 $`(\mathcal K_\sigma)_{\sigma \in \Lambda}`$ がただ一つ存在する。最後の段の上でもう一度充足クラスをとることもできる。

*概略.* $`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$ の証明を一つ上の型で行う。

1. **一段の充足クラス.** 複雑さ $`n`$ までの部分充足クラスは、$`\Pi^2_0`$ 内包公理と $`n`$ についての集合帰納法で存在し、一意である。全体の充足クラスは「ある部分充足クラスに属す」($`\Sigma^2_1`$) とも「すべての部分充足クラスに属す」($`\Pi^2_1`$) とも書ける。よって $`\Pi^2_1`$ 内包公理で存在する。
2. **一意性.** 二つの階層が食い違う段階の集まりは $`\Pi^2_0`$ 内包公理でクラスになる。その最小元をとると矛盾する。
3. **存在.** 階層が存在する段階の集まり $`D`$ は $`\Sigma^2_1`$ である。その補集合は $`\Pi^2_1`$ 内包公理でクラスになる。WO 符号のクラスには最小元があるので (内包公理で $`\lbrace n : w{\upharpoonright}n \cong \text{あるクラスの元} \rbrace`$ を作る)、補集合が空でなければ最小の段階 $`\sigma`$ がとれる。$`\sigma`$ 未満の階層は一意性により $`\Sigma^2_1 = \Pi^2_1`$ の式で貼り合わせられ、1 を使えば $`\sigma`$ にも伸ばせる。これは矛盾である。 $`\square`$

## 4. 初期供給の構成

**補題 C.** $`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash \mathsf S`$。

*概略.* Phyrion は $`\kappa = \omega_1^V`$ とし、Collection の証人を選ぶところで選択公理を使う。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ にはクラスの選択公理がないので、ここでは $`\kappa = \omega_1^L`$ とおき、選択の代わりに $`L`$ の定義可能な整列順序 $`\lt_L`$ を使う。$`\mathsf H`$ を「すべての可算順序数が構成可能な WO 符号を持つ」とする。

- 場合 $`\mathsf H`$ では、$`\kappa`$ は可算順序数全体 ($`\omega_1`$) で、$`L_\kappa`$ は WO 符号と添字の組からなるクラスで表す ($`\Pi^2_0`$ 内包公理)。
- 場合 $`\lnot\mathsf H`$ では、$`\kappa`$ は可算順序数である。その WO 符号は第二階の内包公理で取り出せ、$`L_\kappa`$ は $`\mathsf{ATR}_0`$ で実数として符号化できる。

どちらの場合も、$`L_\kappa \models`$「すべての集合は可算」である。以下の手順は両方の場合に共通である。

1. 補題 B により、$`L_\kappa`$ 上の塔 $`W`$ と $`S = \mathrm{Sat}(\mathcal A)`$, $`\mathcal A = (L_\kappa, \in, W)`$ が存在する。場合 $`\lnot\mathsf H`$ では可算な構造なので $`\mathsf{ATR}_0`$ で足りる。
2. **閉包.** 有限個の元 $`p \in L_\kappa`$ の Skolem 閉包 $`X \prec \mathcal A`$ を、項モデルとして実数で表す。Skolem 関数は $`\mathcal A`$ で定義可能な $`\lt_L`$-最小の証人とする。この実数は、$`S`$ をパラメータとする $`\Pi^2_0`$ の型 1 内包公理で得られる。
3. **推移性.** $`x \in X`$ なら、全射 $`\omega \to x`$ の $`\lt_L`$-最小のものが $`X`$ に入るので、$`x \subseteq X`$ である。よって $`X`$ は推移的で、$`X = L_{\bar\alpha}`$, $`\bar\alpha = X \cap \mathrm{Ord}`$ となる。さらに $`\bar\alpha \lt \kappa`$ である。
   - 場合 $`\mathsf H`$: $`X`$ は可算で、$`\kappa = \omega_1`$ だから。
   - 場合 $`\lnot\mathsf H`$: $`X`$ は構成可能で $`L`$ の中で可算であり、$`\kappa = \omega_1^L`$ は $`L`$ の中で非可算だから。
4. **Separation.** $`b = \lbrace x \in a : \mathcal A \models \varphi(x,p) \rbrace`$ とする。$`\lbrace a, p \rbrace`$ の閉包 $`L_{\bar\alpha}`$ をとると、$`a \subseteq L_{\bar\alpha}`$ であり、$`b`$ は $`(L_{\bar\alpha}, \in, W{\upharpoonright}L_{\bar\alpha})`$ の上で定義できる。Phyrion の 4 節の一致の帰納法により、$`W{\upharpoonright}L_{\bar\alpha}`$ は $`L_{\bar\alpha}`$ の上で計算し直した塔に等しい。この塔は長さ $`(\bar\alpha+1)\cdot\omega`$ の再帰で $`L`$ の中に作れるので、ある $`\gamma`$ について $`b \in L_\gamma`$ となる。$`\gamma`$ は (場合 $`\lnot\mathsf H`$ では $`L`$ の中で) 可算なので、$`\gamma \lt \kappa`$ である。
5. **Collection.** $`x \in a`$ の $`\lt_L`$-最小の証人は、すべて閉包 $`L_{\bar\alpha}`$ に入る。$`L_{\bar\alpha} \in L_\kappa`$ がそれらを含む集合になる。
6. **列.** $`\alpha_0`$ を空集合の閉包の順序数、$`\alpha_{n+1}`$ を $`\lbrace \alpha_n \rbrace`$ の閉包の順序数とする。$`\omega \lt \alpha_0`$ かつ $`\alpha_n \lt \alpha_{n+1}`$ であり、各 $`\alpha_n`$ は $`C`$ に属する。各段は、前の閉包の項モデルを Mostowski 崩壊して $`\alpha_n`$ の WO 符号を得て ($`\mathsf{ATR}_0`$)、それを生成元に次の項モデルを作る操作である。これは $`S`$ をパラメータとし型 2 の量化を含まない式で書けるので、列全体と $`L_\rho`$ 上の塔の符号は $`\Pi^2_0`$ の型 1 内包公理で一つの実数になる。$`\mathrm{Adequate}(\alpha_n)`$ と $`R(k,\eta,\alpha_n,\alpha_m)`$ は、Phyrion の 4 節と同じく初等性から従う。 $`\square`$

## 5. 結論

**定理 (概略).** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ は 1-Y の $`(G, \lt_{\mathrm{lex}})`$ の整礎性を証明する。したがって $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ である。

*証明.* 補題 C と補題 A による。 $`\square`$

**注.**

- $`\Pi^2_1`$ 内包公理を使うのは補題 B (第三階の ATR) だけである。よって上界は、第三階の $`\mathsf{ATR}_0`$ にあたる理論 ($`\Pi^2_0\text{-}\mathsf{CA}_0`$ に $`\Pi^2_0`$ 作用素の超限再帰を加えたもの) でも成り立つと見込まれる。
- $`\Pi^2_0\text{-}\mathsf{CA}_0`$ では足りない。これは $`Z_2`$ の保存拡大であり、$`|Z_2| \lt |\text{1-Y}|`$ だからである。

## 6. $`Z_2`$ と $`\Pi^2_1\text{-}\mathsf{CA}_0`$ の間

**$`k`$ の境界.** lower.md の下界とこの上界を合わせると

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

$`\Pi^2_k\text{-}\mathsf{CA}_0`$ の列には $`k = 0`$ と $`k = 1`$ の間に段がない。よって次が成り立つ。

- $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たす $`k`$ は $`0`$ だけである。
- $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$ を満たす最小の $`k`$ は $`1`$ である。
- $`|\Pi^2_k\text{-}\mathsf{CA}_0| = |\text{1-Y}|`$ となる $`k`$ はない。

**区間の広さ.** $`|Z_2|`$ と $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ の間は広い。一つ下の型では、$`\Pi^1_0\text{-}\mathsf{CA}_0 = \mathsf{ACA}_0`$ と $`\Pi^1_1\text{-}\mathsf{CA}_0`$ の間が対応する。

| 理論 | 順序数 |
|---|---|
| $`\mathsf{ACA}_0`$ | $`\varepsilon_0`$ |
| $`\mathsf{ACA}_0^+`$ (チューリング飛躍の $`\omega`$ 回反復) | $`\varphi_2(\varepsilon_0)`$ |
| $`\mathsf{ATR}_0`$ | $`\Gamma_0`$ |
| $`\mathsf{KP}\omega`$, $`\mathsf{ID}_1`$ | $`\psi_0(\varepsilon_{\Omega+1})`$ |
| $`\Pi^1_1\text{-}\mathsf{CA}_0`$ | $`\psi_0(\Omega_\omega)`$ |

BMS では、この区間は 2 行の行列全体 ($`(0,0)(1,1)`$ から $`(0,0,0)(1,1,1)`$ まで) に当たる。一つ上の型でも、同じ形の理論が $`Z_2`$ と $`\Pi^2_1\text{-}\mathsf{CA}_0`$ の間に並ぶ。

- $`\Pi^2_0\text{-}\mathsf{CA}_0`$ に「実数全体の充足クラスが存在する」を加えた理論。これは $`\mathrm{Con}(Z_2)`$ を証明する。
- 第三階の $`\mathsf{ATR}_0`$ (補題 B の超限再帰)。

**1-Y の位置.** 補題 C が使うのは、$`L_{\omega_1^L}`$ 上の長さ $`(\omega_1+1)\cdot\omega`$ の塔と、その上の充足クラス一つだけである。そこで次の理論を考える。

```math
T_{\mathrm{1Y}} = \Pi^2_0\text{-}\mathsf{CA}_0 + \text{「} L_{\omega_1^L} \text{ 上の塔 } W \text{ と } \mathrm{Sat}(L_{\omega_1^L}, \in, W) \text{ が存在する」}.
```

補題 C の証明は $`T_{\mathrm{1Y}}`$ の中で行える。補題 B により $`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash T_{\mathrm{1Y}}`$ なので、次の上界が得られる (概略)。

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

一つ下の型に移すと、$`\omega_1`$ は $`\omega`$ に当たり、$`T_{\mathrm{1Y}}`$ はチューリング飛躍を長さ $`(\omega+1)\cdot\omega = \omega^2`$ だけ反復する理論に当たる。これは $`\mathsf{ACA}_0^+`$ のすぐ上で、$`\mathsf{ATR}_0`$ より下である。この対応から、1-Y は区間 $`(|Z_2|, |\Pi^2_1\text{-}\mathsf{CA}_0|)`$ の下の方にあると見込まれる。これは見込みであって証明ではない。

## 7. 検査していない点

| 点 | 内容 |
|---|---|
| Phyrion の ZFC 証明 | 紙の証明。一階 ZFC への移行は機械検査されていない (Phyrion のノート 9 節) |
| 補題 A | 有限反射と複写の補題 (Lean では型理論で証明済み) を $`\mathsf{ACA}_0`$ 程度の算術で書き直せること |
| 補題 B | 第三階 ATR の概略。$`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$ の標準的な証明を一つ上の型に移したもの |
| 補題 C | $`L_\kappa`$ の符号化 (場合 $`\mathsf H`$ はクラス、場合 $`\lnot\mathsf H`$ は実数)、$`L_\kappa \models`$「すべての集合は可算」、項モデルによる閉包、Phyrion の一致の帰納法を $`\bar\alpha`$ について行うこと |
