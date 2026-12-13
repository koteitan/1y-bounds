[← Back](README-ja.md) | [Chinese (Simplified)](upper-zh-hans.md) | [Chinese (Traditional)](upper-zh-hant.md) | [English](upper.md) | [Japanese](upper-ja.md) | [Korean](upper-ko.md)

# 1-Y の上界: $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ (証明の概略)

[lower.md](lower-ja.md) の下界と合わせると次の不等式になる。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

$`|\Pi^x_y\text{-}\mathsf{CA}_0|`$ の形の上界としては $`x = 2`$, $`y = 1`$ をとれる。$`y = 0`$ は下界である。よって $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たす最大の $`k`$ は $`0`$ である。

**状態.**

- 証明は、順序 $`P`$ の構成 (1 節)、補題 A' (3 節)、補題 C' (5 節) と、それらの結合 (6 節) からなる。
- 1 節の $`|\text{1-Y}| \lt \mathrm{otp}(P)`$、補題 A'、補題 C'、結合は Lean で検査した ([docs/plan.md](docs/plan-ja.md))。Lean の定理 `OneYBounds.upperBound` は、仮定なしに目標の不等式を結論する。
- 展開の整礎性は [1y-wo-por](https://github.com/koteitan/1y-wo-por) で Lean で証明されている (`Por.expansion_wellFounded`)。型理論での証明なので強さの上界には使えないが、1 節の外側の事実として使うのは問題ない。Lean のプロジェクトはこの定理を import して使う。
- Phyrion は $`Z_3`$ での上界を未確定としている ([1y-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-well-ordering-proof.md) 冒頭)。本稿の概略が正しければ、それより強い上界になる。

意味の層には 1y-wo-por の関係 $`R`$ を使う。1y-wo-por は、Phyrion の証明 ([Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)) の組合せの層をそのまま使い、意味の層を patterns of resemblance による関係に取り替えて、1-Y の整礎性を Lean で証明したものである。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ と $`|T|`$ の定義は [lower.md の 1.4 節](lower-ja.md#14-理論と証明論的順序数) のとおりである。$`\Pi^2_0\text{-}\mathsf{CA}_0`$ の定義は [pi20-ca0-definition.md](pi20-ca0-definition-ja.md) にある。

## 1. 証明の形

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

**木と順序.** $`\mathcal T`$ を次の有限列 $`\sigma`$ 全体の木とする。

```math
\sigma = \bigl(D_0, (D_1, \pi_1), (D_2, \pi_2), \ldots\bigr) \quad (\text{有限列})
```

各 $`D_l`$ は空でない図式 (1-Y の列の山を表す有限のグラフ) であり、$`l \ge 1`$ の $`\pi_l`$ は段 $`(D_{l-1}, D_l)`$ の証書として検査器に受理されるものである (3 節)。$`P`$ は、$`\mathcal T`$ の Kleene–Brouwer 順序を $`\mathbb N`$ に移したものである。$`\mathcal T`$ の符号でない数は、すべての節点より下に、数の大小で並べる。

**外側の事実.** 次を Lean の型理論で示した。

- $`P`$ は算術的な論理式で表される再帰的な線形順序である。
- 空でない列 $`s`$ と $`N`$ について $`s[N]`$ が空でなければ、段 $`(D(s), D(s[N]))`$ に受理される証書がある。ここで $`D(s)`$ は $`s`$ の山の図式である。
- 生成された列の集合 $`G`$ で $`t \lt_{\mathrm{lex}} s`$ なら、ある $`N`$ で $`t \le_{\mathrm{lex}} s[N]`$ である。これには展開の整礎性を使う。
- 以上から $`\mathrm{otp}(P) \gt |\text{1-Y}|`$ である。

**残り.** $`\mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$ には、$`\Pi^2_1\text{-}\mathsf{CA}_0`$ が $`P`$ の整礎性 $`\mathrm{WO}(P)`$ (集合についての最小元原理) を証明すればよい。完全性定理により、$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデル $`M`$ で $`\mathrm{WO}(P)`$ が成り立つことを示せばよい。$`M`$ からクラスを除いた構造 $`M_2`$ は $`Z_2`$ のモデルであり、$`\mathrm{WO}(P)`$ は $`M`$ と $`M_2`$ で同じ集合について述べる。そこで次の二つを示す。

- 補題 C': $`M_2`$ に、供給文 $`\mathsf S`$ を満たす集合がある (5 節)。
- 補題 A': $`Z_2 + \mathsf S`$ のすべてのモデルで $`\mathrm{WO}(P)`$ が成り立つ (3 節)。

## 2. 意味の層: 1y-wo-por の関係 R

定義は 1y-wo-por の [設計ノート](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) の 3 節のとおりである。ただし層の添字を $`i`$, $`j`$ と書く。

**構造.** 高さ $`\gamma`$、段 $`(i,\eta) \in \mathbb N \times \mathrm{Ord}`$ の構造を次で定める。

```math
\mathfrak A^{\gamma}_{i,\eta} = \bigl(\gamma;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}_j)_{j \lt i},\ (\mathrm{Top}_{i,\xi})_{\xi \lt \eta}\bigr)
```

```math
\begin{aligned}
\mathrm{Rel}_j(x,y,z) &:\iff R(j,x,y,z),\cr
\mathrm{Top}_j(\xi,x) &:\iff R(j,\xi,x,\gamma) \qquad (j \lt i),\cr
\mathrm{Top}_{i,\xi}(x) &:\iff R(i,\xi,x,\gamma) \qquad (\xi \lt \eta).
\end{aligned}
```

**関係.**

```math
R(i,\eta,a,b) :\iff \eta \le a \lt b \ \land\ \mathfrak A^{a}_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^{b}_{i,\eta} .
```

右辺は、段 $`(i,\eta)`$ の言語のすべての $`\Sigma_1`$ 論理式と、$`a`$ 未満のすべてのパラメータについて、二つの構造での真偽が一致することである。$`R`$ は (上端 $`b`$、層 $`i`$、添字 $`\eta`$) の辞書式順序による整礎再帰で定まる。定義が読む $`R`$ の値は、どれも鍵が小さい。

**性質.** 1y-wo-por は次を示した。

- 推移性、$`R(i,\eta,a,b) \Rightarrow a \lt b`$、弱化 ($`\eta' \lt \eta`$ かつ $`R(i,\eta,p,q)`$ なら $`R(i,\eta',p,q)`$)。
- 有限反映: 有限の図式のラベル付け $`f`$ が、ある上端への要求を満たせば、図式を表現するラベル付け $`f'`$ で、$`\mathrm{cut}`$ より下では $`f`$ と一致し、値がすべて $`f(\mathrm{cut})`$ 未満で、同じ要求を上端 $`f(\mathrm{cut})`$ について満たすものがある。
- 鎖: ある $`c_0 \lt c_1 \lt \cdots \lt \omega_1`$ が、すべての $`i`$ と $`r \le p \lt q`$ について $`R(i, c_r, c_p, c_q)`$ を満たす。

**鎖の作り方.** 上端 $`\kappa`$ を固定し、周りの構造と良い点を次で定める。1y-wo-por では $`\kappa = \omega_1`$ である。

```math
\mathfrak B_\kappa = \bigl(\kappa;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}^\kappa_j)_{j \in \mathbb N}\bigr), \qquad \mathrm{Top}^\kappa_j(\xi,x) :\iff R(j,\xi,x,\kappa)
```

```math
\mathrm{Good}(\delta) :\iff \mathfrak B_\kappa{\restriction}\delta \preccurlyeq_{\Sigma_1} \mathfrak B_\kappa
```

1. 上端の絶対性: $`\mathrm{Good}(\delta)`$ かつ $`\delta \lt \kappa`$ なら、すべての $`j`$ と $`\zeta, x \lt \delta`$ について $`R(j,\zeta,x,\delta) \iff R(j,\zeta,x,\kappa)`$ である。$`(j,\zeta)`$ についての帰納法で示す。
2. よって $`\delta \lt \delta'`$ がともに $`\mathrm{Good}`$ なら、すべての $`i`$ と $`\eta \le \delta`$ について $`R(i,\eta,\delta,\delta')`$ である。
3. $`\Sigma_1`$ 論理式 $`\varphi`$ とパラメータ $`\vec u`$ について、$`h(\varphi,\vec u)`$ を、$`\mathfrak B_\kappa \models \varphi(\vec u)`$ なら証人がとれる最小の高さ、そうでなければ $`0`$ とする。$`\mathrm{next}(\gamma) = \max\bigl(\gamma, \sup_{\varphi, \vec u \lt \gamma} h(\varphi,\vec u)\bigr) + 1`$, $`\lambda(\gamma) = \sup_m \mathrm{next}^m(\gamma)`$ とおく。$`\lambda(\gamma) \lt \kappa`$ なら $`\mathrm{Good}(\lambda(\gamma))`$ である。
4. $`c_0 = \lambda(0)`$, $`c_{n+1} = \lambda(c_n)`$ とする。

3 の $`\lambda(\gamma) \lt \omega_1`$ には $`\omega_1`$ の正則性 (選択公理) を使う。補題 C' ではここを取り替える。

## 3. 供給文と補題 A'

**供給文.** $`\mathsf S`$ は次の主張である。

> 集合 $`\alpha \subseteq \mathbb N`$、関係 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、列 $`c : \mathbb N \to \alpha`$ が存在して、次を満たす。
>
> - (S1) $`\prec`$ は推移的で、$`\alpha`$ と交わる集合には $`\prec`$ の極小元がある。
> - (S2) $`R(i,\eta,a,b)`$ なら $`a \prec b`$ である。$`\eta' \prec \eta`$ かつ $`R(i,\eta,p,q)`$ なら $`R(i,\eta',p,q)`$ である。
> - (S3) モデルの中のすべての図式 (大きさが非標準でもよい) について、有限反映が成り立つ。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$ であり、すべての $`i`$ と $`r \le p \lt q`$ について $`R(i, c_r, c_p, c_q)`$ である。

(S1) は $`\Pi^1_1`$ で、残りは算術的なので、$`\mathsf S`$ は $`\Sigma^1_2`$ 文である。ZFC では、2 節の $`R`$ と鎖を $`\rho = \sup_n c_n`$ 未満に制限したものが $`\mathsf S`$ を満たす。

**補題 A'.** $`Z_2 + \mathsf S`$ のすべてのモデルで $`\mathrm{WO}(P)`$ が成り立つ。Lean で検査した。

*証明.*

**証書.** 1y-wo-por の 1 段の補題 (展開した図式にも、末尾のラベルが小さい表現がある) は、ラベルの構造の 4 つの性質 (推移性、$`R`$ から $`\prec`$、弱化、有限反映) しか使わず、整礎性を使わない。この 4 つを推論規則とし、図式の辺を仮定とする体系で、記号の項から構造を自由に生成すると、4 つの性質を満たす。そこに 1 段の補題を適用し、得られた導出を書き下したものが証書である。証書は行の列で、各行は 4 つの規則の 1 回の適用か、仮定である。検査器は、各行の前提が前の行にあることと、最後の事実の形を調べる。これは算術的な述語である。Goucher は BMS (BM4) で同じ方法を使った。

**健全性.** $`Z_2 + \mathsf S`$ のモデルの中で、図式 $`D`$ の表現 $`g`$ と、段 $`(D, D')`$ に受理された証書があれば、$`D'`$ の表現 $`g'`$ で、末尾のラベルが $`g`$ の末尾のラベルより $`\prec`$ で小さいものがある。証明は行についての帰納法である。証書の長さは非標準でもよい。帰納法の仮定は、項からラベルへの関数 $`E`$ (集合) で、ここまでの行の事実が $`E`$ のもとで真になるものがあることである。有限反映の行で新しい項が現れたら、(S3) で証人をとって $`E`$ を広げる。

**最小元.** 集合 $`X`$ が空でなく、$`P`$ の最小元を持たないとする。

1. $`X`$ は $`\mathcal T`$ の符号でない数を含まない。含めば、その中で最小の数が $`P`$ の最小元になる。
2. $`Q`$ を、$`X`$ のある元が延長し、$`X`$ のどの元もそれより左にない節点の集合とする。$`Q`$ は算術的に定義できる。根は $`Q`$ に属する。$`Q`$ の節点には $`Q`$ に属する子がある。$`X`$ の元でその節点を真に延長するものの、次の項の最小値をとればよい。
3. $`Y`$ を、$`Q`$ の根でない節点の最後の図式の表現の、末尾のラベル全体とする。$`Y`$ の定義は表現 (集合) についての量化を含むが、$`Z_2`$ の内包公理はすべての論理式について成り立つ。
4. 根の子の図式は (S4) の鎖で表現できるので、$`Y`$ は空でない。健全性により、$`Y`$ のどの元にも、それより $`\prec`$ で小さい $`Y`$ の元がある。これは (S1) に反する。 $`\square`$

無限の道は作らない。1-Y の組合せの層 (約 29,000 行) を、モデルの中で証明し直す必要もない。

## 4. 第三階の ATR

**補題 B.** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ で次が成り立つ。$`\Lambda`$ をクラス上の整列順序 (たとえば $`\omega \times \omega_1`$、順序数は WO 符号で表す) とし、$`\mathcal C`$ を実数の符号で与えたクラス構造とする。このとき、各段階で直前までの述語を加えた構造の完全な充足クラスをとる階層 $`(\mathcal K_\tau)_{\tau \in \Lambda}`$ がただ一つ存在する。最後の段の上でもう一度充足クラスをとることもできる。

*概略.* $`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$ の証明を一つ上の型で行う。

1. **一段の充足クラス.** 複雑さ $`d`$ までの部分充足クラスは、$`\Pi^2_0`$ 内包公理と $`d`$ についての集合帰納法で存在し、一意である。全体の充足クラスは「ある部分充足クラスに属す」($`\Sigma^2_1`$) とも「すべての部分充足クラスに属す」($`\Pi^2_1`$) とも書ける。よって $`\Pi^2_1`$ 内包公理で存在する。
2. **一意性.** 二つの階層が食い違う段階の集まりは $`\Pi^2_0`$ 内包公理でクラスになる。その最小元をとると矛盾する。
3. **存在.** 階層が存在する段階の集まり $`F`$ は $`\Sigma^2_1`$ である。その補集合は $`\Pi^2_1`$ 内包公理でクラスになる。WO 符号のクラスには最小元があるので (内包公理で $`\lbrace d : w{\upharpoonright}d \cong \text{あるクラスの元} \rbrace`$ を作る)、補集合が空でなければ最小の段階 $`\tau`$ がとれる。$`\tau`$ 未満の階層は一意性により $`\Sigma^2_1 = \Pi^2_1`$ の式で貼り合わせられ、1 を使えば $`\tau`$ にも伸ばせる。これは矛盾である。 $`\square`$

5 節で使うのは、各段が前の段をパラメータとする $`\Pi^2_0`$ の作用素で、充足クラスをとらない場合である。そこでは 1 が要らない。

## 5. 補題 C'

**補題 C'.** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ のモデル $`M`$ からクラスを除いた構造 $`M_2`$ には、$`\mathsf S`$ を満たす集合がある。Lean で検査した。

$`M`$ の中で考える。可算順序数は WO 符号 (実数) で表す。$`\kappa`$ を可算順序数全体 (WO 符号のクラス) とする。選択公理も $`L`$ も使わない。

**R の下向きの半分.** 2 節の $`R`$ の代わりに、その下向きの半分 $`R^-`$ を使う。

- 層 $`i`$ の質問 $`\Phi`$ は、図式 (大きさと原子の列)、切れ目 $`\mathrm{cut}`$、上端への要求の列の組である。原子 $`(l,r,p,c)`$ は $`r \le p \lt c`$ を満たす。要求 $`(l,r,p)`$ は $`l \le i`$, $`r \le p`$ を満たし、$`l = i`$ なら $`r \lt \mathrm{cut}`$ である。
- パラメータ $`f`$ は、$`\mathrm{cut}`$ 未満の列に順序数を割り当てる関数である。
- $`\Phi`$ が $`f`$ について高さ $`\gamma`$ で成り立つ ($`\mathrm{Sat}_\gamma(\Phi,f)`$) とは、$`\mathrm{cut}`$ 未満で $`f`$ と一致し、値がすべて $`\gamma`$ 未満の増加関数 $`g`$ で、各原子について $`R^-(l, g(r), g(p), g(c))`$、各要求について $`R^-(l, g(r), g(p), \gamma)`$ となるものがあることである。$`g`$ を証人という。

```math
R^-(i,\eta,x,y) :\iff \eta \le x \lt y \land \forall \Phi\, \forall f\, \bigl(\mathrm{Sat}_y(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)
```

ここで $`\Phi`$ は層 $`i`$ の質問を動き、$`f`$ は、値が $`x`$ 未満で、層 $`i`$ の要求 $`(i,r,p)`$ の根 $`f(r)`$ が $`\eta`$ 未満のパラメータを動く。$`\mathrm{Sat}_\gamma`$ は $`\mathfrak A^\gamma_{i,\eta}`$ の正の存在論理式 (原子は $`\mathrm{Rel}_l`$、要求は $`\mathrm{Top}`$) である。$`R^-(i,\eta,x,y)`$ は、$`\mathfrak A^x_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^y_{i,\eta}`$ のうち $`y`$ から $`x`$ への向きを、この形の論理式に限ったものである。$`\mathrm{Sat}_y`$ が読む $`R^-`$ の値は、どれも 2 節の鍵の順序で小さい。

1. **可算な高さの R.** WO 符号の上で、$`R^-`$ は鍵の順序に沿った超限再帰で定まる。各段は算術的なので $`Z_2`$ のモデルの中で行える。(S1)–(S3) は、すべての $`Z_2`$ のモデルのすべての WO 符号について成り立つ。ここまでは Lean で検査した。始切片が同型な符号の上の $`R^-`$ は同型で移り合うので、$`R^-`$ を可算順序数の上の関係とみなせる。

2. **補題 D (良い点の鎖).** 上端 $`\beta`$ の良い点を $`\mathrm{Good}_\beta(\delta) :\iff \delta \lt \beta \land \forall i\ R^-(i,\delta,\delta,\beta)`$ とする。$`\delta \lt \delta'`$ がともに $`\mathrm{Good}_\beta`$ なら、すべての $`i`$ と $`\eta \le \delta`$ について $`R^-(i,\eta,\delta,\delta')`$ である。

   *証明.* $`\Phi`$ を層 $`i`$ の質問、$`f`$ を値が $`\delta`$ 未満で根が $`\eta`$ 未満のパラメータとし、$`\mathrm{Sat}_{\delta'}(\Phi,f)`$ の証人 $`g`$ をとる。$`g`$ の要求 $`(l,r,p)`$ について $`R^-(l, g(r), g(p), \delta')`$ である。ここから $`R^-(l, g(r), g(p), \beta)`$ が出る。実際、層 $`l`$ の質問が高さ $`\beta`$ で成り立てば、それを層 $`l+1`$ の質問とみて $`\mathrm{Good}_\beta(\delta')`$ を使うと高さ $`\delta'`$ で成り立ち、$`R^-(l, g(r), g(p), \delta')`$ により高さ $`g(p)`$ で成り立つ。よって $`g`$ は $`\mathrm{Sat}_\beta(\Phi,f)`$ の証人である。$`\mathrm{Good}_\beta(\delta)`$ により $`\mathrm{Sat}_\delta(\Phi,f)`$ である。 $`\square`$

   よって、$`\mathrm{Good}_\beta`$ の点の増加列は (S4) を満たす。

3. **上端の述語.** $`\mathrm{Top}_i(\eta,x)`$ を、$`(i,\eta) \in \mathbb N \times \kappa`$ の辞書式順序による再帰で定める。

   $`\mathrm{Top}_i(\eta,x) :\iff \eta \le x \land \forall \Phi\ \forall f\ \bigl(\mathrm{Sat}_\kappa(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)`$

   $`\mathrm{Sat}_\kappa(\Phi,f)`$ は、値が可算順序数の証人 $`g`$ で、要求を $`\mathrm{Top}_l(g(r), g(p))`$ で満たすものがあることである。読む段 $`(l, g(r))`$ は、どれも $`(i,\eta)`$ より前にある。各段は前の段をパラメータとする $`\Pi^2_0`$ の作用素なので、補題 B により $`\mathrm{Top}`$ はクラスとして存在する。以下、$`R^-(i,\eta,x,\kappa)`$ は $`\mathrm{Top}_i(\eta,x)`$ のことと読み、$`\mathrm{Good}_\kappa(\delta) :\iff \forall i\ \mathrm{Top}_i(\delta,\delta)`$ とする。

4. **補題 E (上端の置き換え).** $`\tau`$ を可算順序数か $`\kappa`$ とし、$`\nu \lt \tau`$ とする。パラメータの値が $`\nu`$ 未満の質問が高さ $`\tau`$ で成り立てば、値が $`\nu`$ 未満の証人がとれるとする。このとき、$`\eta \le x \lt \nu`$ なら $`R^-(i,\eta,x,\nu) \iff R^-(i,\eta,x,\tau)`$ であり、$`\mathrm{Good}_\tau(\nu)`$ である。

   *証明.* 同値は $`(i,\eta)`$ についての帰納法で示す。層 $`i`$ で根が $`\eta`$ 未満の質問について、$`\mathrm{Sat}_\nu`$ は、値が $`\nu`$ 未満で要求を上端 $`\nu`$ の $`R^-`$ で満たす証人があることである。帰納法の仮定により、これは要求を上端 $`\tau`$ の $`R^-`$ で満たすことと同じである。仮定により、これは $`\mathrm{Sat}_\tau`$ と同値である。よって $`R^-(i,\eta,x,\nu)`$ と $`R^-(i,\eta,x,\tau)`$ の定義は一致する。$`\mathrm{Good}_\tau(\nu)`$ も、同値を要求に使って同じように示せる。 $`\square`$

5. **名前.** 次の操作で作る項の値を名前という。
   - 最小の証人の高さ $`h_\tau(\Phi,f)`$: $`\mathrm{Sat}_\tau(\Phi,f)`$ が成り立つとき、値がすべて $`h`$ 以下の証人 (要求は上端 $`\tau`$) がとれる最小の $`h`$。$`\tau`$ は $`\kappa`$ か項の値で、$`f`$ の値は項の値である。
   - 次の良い点: 項の値 $`\gamma`$ より大きい最小の $`\mathrm{Good}_\tau`$ の点。$`\tau`$ は $`\kappa`$ か項の値である。

   項は数で番号付けられ、項の値は $`\mathrm{Top}`$ をパラメータとする $`\Pi^2_0`$ の論理式で定まる。最小の証人は順序数なので、選択なしに定まる。名前の順序 (項の値の大小) は内包公理で集合になる。$`f`$ の値に名前があれば、その名前の有限列 (モデルの中で有限) は内包公理と帰納法でとれる。

   **最初の隙間.** 名前のない最小の可算順序数 $`\nu_0`$ がある。さらに次のどちらかが成り立つ。
   - (a) 名前はすべて $`\nu_0`$ 未満である。
   - (b) $`\nu_0`$ より大きい最小の名前 $`\nu_1`$ があり、$`\nu_1`$ 未満の名前は $`\nu_0`$ 未満のものだけである。

   名前のない可算順序数があるのは、すべてに名前があれば、名前の順序の型 (可算順序数) が自分自身より大きくなるからである。Goucher は z2_eq_bm4 で、BM4 の種を選択公理なしに作るのに同じ方法を使った ([FirstGap.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Converse/FirstGap.lean) の `firstGap` と `nextNamed`)。

6. **鎖.** $`\nu_0`$ 未満の順序数にはすべて名前がある。
   - 場合 (a): $`\tau = \kappa`$, $`\beta = \nu_0`$ とする。$`h_\kappa(\Phi,f)`$ は名前なので $`\nu_0`$ 未満である。補題 E により $`\mathrm{Good}_\kappa(\nu_0)`$ であり、$`\delta \lt \nu_0`$ について $`\mathrm{Good}_\kappa(\delta) \iff \mathrm{Good}_{\nu_0}(\delta)`$ である。
   - 場合 (b): $`\tau = \beta = \nu_1`$ とする。$`h = h_{\nu_1}(\Phi,f)`$ は名前で、高さ $`\nu_1`$ の証人の値の最大値以下なので $`\nu_1`$ 未満である。(b) により $`h`$ は $`\nu_0`$ 未満である。補題 E により $`\mathrm{Good}_{\nu_1}(\nu_0)`$ である。

   どちらの場合も、$`\gamma \lt \nu_0`$ の次の $`\mathrm{Good}_\tau`$ の点は名前を持ち、$`\nu_0`$ 以下なので $`\nu_0`$ 未満であり、$`\mathrm{Good}_\beta`$ である。よって $`\mathrm{Good}_\beta`$ の点は $`\nu_0`$ の下で非有界である。$`c_0`$ を最小の $`\mathrm{Good}_\beta`$ の点、$`c_{n+1}`$ を $`c_n`$ より大きい最小の $`\mathrm{Good}_\beta`$ の点とする。これは $`\beta+1`$ の WO 符号の上の $`R^-`$ から算術的に定まるので、$`c`$ は集合である。

7. **S.** $`\alpha`$ を $`\beta+1`$ の WO 符号の領域、$`\prec`$ をその順序、$`R`$ をその上の $`R^-`$、$`c`$ を 6 の列とする。(S1)–(S3) は 1 による。(S4) は 6 と補題 D による。 $`\square`$

**選択公理を使わないこと.** 1y-wo-por は $`\omega_1`$ の正則性 (選択公理) を 2 節の 3 で使う。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ にはクラスの選択公理がなく、$`\omega_1`$ の正則性も証明しない。Feferman–Lévy のモデルでは $`\omega_1`$ の共終数が $`\omega`$ だが、その $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ は内包公理をすべて満たすからである。ここでは閉包点の代わりに名前の最初の隙間を使う。名前は数で番号付けられ、最小の証人は選択なしに定まるので、選択公理も $`L`$ も要らない。

## 6. 結論

**定理 (概略).** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ は $`P`$ の整礎性を証明する。したがって $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$ である。

*証明.* 補題 C' と補題 A' により、$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで $`\mathrm{WO}(P)`$ が成り立つ。完全性定理により導出がある。1 節の外側の事実と合わせる。補題 C' とこの結合は Lean で検査した (`Supplied.lemmaC`、`OneYBounds.upperBound`)。 $`\square`$

**注.**

- $`\Pi^2_1`$ 内包公理を使うのは補題 B (第三階の ATR) だけであり、補題 C' が補題 B を使うのは 2 つの再帰だけである。よって上界は、第三階の $`\mathsf{ATR}_0`$ と、それより弱い理論 $`T_{\mathrm{1Y}}`$ でも成り立つ。7 節を見よ (Lean で検査した)。
- $`\Pi^2_0\text{-}\mathsf{CA}_0`$ では足りない。これは $`Z_2`$ の保存拡大であり、$`|Z_2| \lt |\text{1-Y}|`$ だからである。

## 7. $`Z_2`$ と $`\Pi^2_1\text{-}\mathsf{CA}_0`$ の間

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

**1-Y の位置.** 補題 C' が補題 B を使うのは 2 つの再帰だけである。1 つ目は上端の述語 $`\mathrm{Top}`$ を、長さ $`\omega_1 \cdot \omega`$ の順序 (層、および各層の中では可算順序数) に沿って作る。2 つ目は名前の値のクラス $`\mathrm{VC}`$ を作り、$`\mathrm{Top}`$ をパラメータにとる。名前の値は、番号がより小さい名前の値だけを読む。よって 2 つ目の再帰は名前の番号の順序に沿い、その長さは $`\omega`$ である (`Val.stageVal_local`)。証明の残りは $`\Pi^2_0`$ 内包公理だけを使う。そこで次の公理を使う。

**再帰公理.** $`\lhd`$ と $`\theta`$ を $`\Pi^2_0`$ 論理式とする。パラメータを含んでよい。$`X \lhd Y`$ は集合の上の関係であり、$`\theta(H, X)`$ はクラス変数 $`H`$ と集合変数 $`X`$ をもつ。$`\mathrm{Rec}(\lhd, \theta)`$ は、パラメータのすべての値について次を述べる。次の 1–3 を仮定する。

1. $`\lhd`$ は推移的である。
2. 空でないすべてのクラスは $`\lhd`$ 極小元をもつ。
3. $`\theta(H, X)`$ が成り立つかどうかは、$`Y \lhd X`$ である集合 $`Y`$ のうちどれが $`H`$ に属するかだけで決まる。

このとき、すべての集合 $`X`$ について $`X \in H \leftrightarrow \theta(H, X)`$ となるクラス $`H`$ がある。

次の 2 つの理論を定める。$`\lhd_{\mathrm{Top}}`$ は $`\mathrm{Top}`$ の再帰の順序であり、$`\lhd_{\mathrm{layer}}`$ は層だけを比べる順序である ($`\mathrm{VC}`$ では名前の番号を比べる)。$`\theta_{\mathrm{Top}}`$、$`\theta_{\mathrm{VC}}`$ は $`\mathrm{Top}`$ と $`\mathrm{VC}`$ の段である。$`\mathrm{Top}`$ の段 $`\theta^{\le b}_{\mathrm{Top}}(H, X)`$ は数のパラメータ $`b`$ をもち、「$`X`$ の層が $`b`$ より上である、または $`\theta_{\mathrm{Top}}(H, X)`$」を表す。その解は $`b`$ 以下の層で $`\mathrm{Top}`$ と一致し、それより上の層の集合をすべて含む。

```math
\begin{aligned}
\mathsf{ATR}^3_0 &= \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd, \theta) : \lhd, \theta \text{ は } \Pi^2_0 \text{ 論理式} \rbrace ,\cr
T_{\mathrm{1Y}} &= \Pi^2_0\text{-}\mathsf{CA}_0 + \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le b}_{\mathrm{Top}}) + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
\end{aligned}
```

$`\mathsf{ATR}^3_0`$ は、補題 B の形の第三階の $`\mathsf{ATR}_0`$ を、充足クラスをとらない $`\Pi^2_0`$ 作用素に限ったものである。$`T_{\mathrm{1Y}}`$ は、補題 C' が使う 2 つの再帰だけをもつ部分理論である。

**定理 (Lean で検査した).**

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

ここで $`|T|`$ は [lower.md の 1.4 節](lower-ja.md#14-理論と証明論的順序数) のとおりに定める。3 つの理論は第三階算術の標準モデルで真なので、その定義の順序は整列順序である。

*証明.*

1. $`T_{\mathrm{1Y}}`$ のすべてのモデルで補題 C' が成り立つ (`Supplied.lemmaC_rec`、`Weak.lemmaC_1Y`)。6 節と同様に $`T_{\mathrm{1Y}}`$ は $`\mathrm{WO}(P)`$ を導き、$`|\text{1-Y}| \lt \mathrm{otp}(P) \le |T_{\mathrm{1Y}}|`$ である (`Weak.oneY_lt_pto1Y`)。
2. $`T_{\mathrm{1Y}}`$ の公理は $`\mathsf{ATR}^3_0`$ の公理である (`Weak.pto1Y_le_ptoATR`)。
3. 補題 B により、$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルは $`\mathsf{ATR}^3_0`$ のモデルである (`ClassRec.recFix_of_one`、`Weak.models_of_one`)。完全性定理により、$`\mathsf{ATR}^3_0`$ の定理は $`\Pi^2_1\text{-}\mathsf{CA}_0`$ の定理である (`Weak.ptoATR_le_pto₃`)。 $`\square`$

2 つの $`\le`$ が真の不等号かどうかは検査していない。

**層の制限.** 補題 A' が (S4) を使うのは、証明の手順 4 で根の子の最初の図式を表現するときだけである。そこで効くのは、その図式の原子の層だけである。$`\mathsf S_L`$ を、(S4) を層 $`i \lt L`$ に限った $`\mathsf S`$ とする。$`P_L`$ を、道の最初の図式の原子がすべて $`L`$ 未満の層にあるときだけ符号を節点とみなす $`P`$ とする。それ以外の数は先頭に $`\mathbb N`$ の順で並ぶ。

- $`P_L`$ の補題 A': $`Z_2 + \mathsf S_L`$ のすべてのモデルで $`\mathrm{WO}(P_L)`$ が成り立つ (`Minimum.minimumL`)。$`P`$ の補題 A' には、すべての $`L`$ についての $`\mathsf S_L`$ で足りる (`Minimum.minimum_all`)。
- $`\mathsf S_L`$ の補題 C' は $`\mathrm{Top}`$ を $`L`$ 以下の層でしか読まない。よって $`\mathrm{Top}`$ には再帰 $`\mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}})`$ で足りる。$`L`$ 以下の層の上で、この再帰の長さは $`\omega_1 \cdot (L+1)`$ である (`Supplied.lemmaC_rec`)。$`\mathrm{VC}`$ の再帰は変わらない。
- $`P`$ では、節点の子孫は節点の最初の図式を保つ。$`L(m)`$ を種 $`(1, m+1)`$ の図式の原子の層の上限とする。すると 1-Y における $`(1, m+1)`$ の順位は $`\mathrm{otp}(P_{L(m)})`$ より小さい (`Layer.typein_seed_lt_type`)。

次のように定める。$`L`$ は数詞である。

```math
T_{\lt\omega} = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}}) : L \in \mathbb N \rbrace + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
```

**定理 (Lean で検査した).**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}| .
```

*証明.*

1. 上の 3 点から、$`T_{\lt\omega}`$ はすべての $`L`$ について $`\mathrm{WO}(P_L)`$ を導く。種は 1-Y の中で共終なので、$`|\text{1-Y}| = \sup_m (\mathrm{rank}((1,m+1)) + 1) \le \sup_L \mathrm{otp}(P_L) \le |T_{\lt\omega}|`$ である (`Weak.oneY_le_ptoOmega`)。
2. $`T_{\mathrm{1Y}}`$ のモデルでは、$`b = L`$ とした $`\theta^{\le b}_{\mathrm{Top}}`$ の再帰は $`\theta^{\le L}_{\mathrm{Top}}`$ の再帰である。よって $`T_{\mathrm{1Y}}`$ のすべてのモデルは $`T_{\lt\omega}`$ のモデルである (`Weak.models_omega`, `Weak.ptoOmega_le_pto1Y`)。$`\square`$

手順 1 で得られるのは $`\le`$ だけである。1 つの $`L`$ では $`P`$ に足りず、$`\mathrm{otp}(P_L)`$ が $`|\text{1-Y}|`$ を超えるかどうかは分かっていない。$`\mathrm{VC}`$ の再帰の長さは $`\omega`$ である。よって $`T_{\lt\omega}`$ のどの再帰も $`\omega_1 \cdot \omega`$ より短い。

一つ下の型に移すと、$`\omega_1`$ は $`\omega`$ に当たる。すると $`T_{\mathrm{1Y}}`$ は、チューリング飛躍を長さ $`\omega \cdot \omega = \omega^2`$ だけ反復し、続いて長さ $`\omega`$ だけ反復する理論に当たる (2 回目は 1 回目をパラメータにとる)。これは $`\mathsf{ACA}_0^+`$ より上で、$`\mathsf{ATR}_0`$ より下である。この対応から、1-Y は区間 $`(|Z_2|, |\Pi^2_1\text{-}\mathsf{CA}_0|)`$ の下の方にあると見込まれる。これは見込みであって証明ではない。

同じ対応で、$`T_{\lt\omega}`$ は、各 $`L`$ についてチューリング飛躍を長さ $`\omega \cdot (L+1)`$ だけ反復し、それをパラメータにとって長さ $`\omega`$ の反復を行う理論に当たる。これらの反復は $`\mathsf{ACA}_0^+`$ で行える。次にこれを第三階で正確に述べる。

**長さ $`\omega_1`$ の再帰.** 数 $`c`$ に対し、符号化された組の上の順序 $`\lhd^c_{\omega_1}`$ を次で定める。$`Y`$ の層が $`c`$ より下で $`X`$ の層がそうでないとき、または両方の層が $`c`$ より下でなく $`Y`$ の順序数が $`X`$ の順序数より小さいとき、$`Y \lhd^c_{\omega_1} X`$ とする。$`c`$ より下の層の組は、最下部で 1 つのかたまりになる。その上では順序は可算順序数に従うので、長さは $`1 + \omega_1 = \omega_1`$ である。次のように定める。

```math
\Pi^2_0\text{-}\mathsf{CA}_0^+ = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd^c_{\omega_1}, \theta), \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta) : \theta \text{ は } \Pi^2_0 \text{ 論理式} \rbrace .
```

ここで $`c`$ は再帰のパラメータである。一つ下の型に移すと、$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ は $`\mathsf{ACA}_0`$ に長さ $`\omega`$ の算術的再帰を加えた理論に当たり、これは $`\mathsf{ACA}_0^+`$ と同値である。

**定理 (Lean で検査した).**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0| .
```

*証明.*

1. $`T'`$ を、層が $`c`$ より下のすべての $`X`$ で $`X \in T' \leftrightarrow \theta_{\mathrm{Top}}(T', X)`$ を満たすクラスとする。段 $`\theta(H, X)`$ を、$`X`$ の層が $`c`$ より下なら $`X \in T'`$、そうでなければ $`\theta^{\le c}_{\mathrm{Top}}(H, X)`$ とする。層 $`c`$ で $`\theta_{\mathrm{Top}}`$ が読むのは、より下の層と、層 $`c`$ のより小さい順序数だけであり、これらはすべて $`\lhd^c_{\omega_1}`$ で下にある。よって $`\mathrm{Rec}(\lhd^c_{\omega_1}, \theta)`$ が使え、その解は $`\theta^{\le c}_{\mathrm{Top}}`$ の再帰の解になる (`Plus.step`)。
2. $`c`$ より下の層がない $`c = 0`$ から始め、手順 1 を $`L+1`$ 回使う。これで各数詞 $`L`$ について $`\theta^{\le L}_{\mathrm{Top}}`$ の再帰が得られる (`Plus.exists_topL`)。$`\mathrm{VC}`$ の再帰は $`\mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta)`$ の一例である。よって $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ のどのモデルも $`T_{\lt\omega}`$ のモデルである (`Plus.models_omega`, `Plus.ptoOmega_le_ptoPlus`)。
3. $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ の公理は $`\mathsf{ATR}^3_0`$ の公理である (`Plus.ptoPlus_le_ptoATR`)。$`\square`$

よって上界は $`\mathsf{ACA}_0^+`$ の第三階での類似物に達する。左の 2 つの $`\le`$ が真の不等号かどうか、また $`|\Pi^2_0\text{-}\mathsf{CA}_0^+|`$ の値は分かっていない。

## 8. 検査していない点

| 点 | 内容 |
|---|---|
| 補題 B の一般の形 | 充足クラスをとる形は概略である。5 節で使う形 (充足クラスをとらない場合) は Lean で検査した (`ClassRec.exists_fix`) |
| 7 節 | $`\lvert T_{\mathrm{1Y}}\rvert \lt \lvert\mathsf{ATR}^3_0\rvert`$ と $`\lvert\mathsf{ATR}^3_0\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ が成り立つかは検査していない。$`\lvert T_{\mathrm{1Y}}\rvert`$ と $`\lvert\mathsf{ATR}^3_0\rvert`$ の値は計算していない。$`\lvert T_{\lt\omega}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ と $`\lvert T_{\lt\omega}\rvert \lt \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ が成り立つか、$`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ と $`\lvert T_{\mathrm{1Y}}\rvert`$ の大小、$`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ の値も検査していない |
