[← Back](README-zh-hans.md) | [Chinese (Simplified)](upper-zh-hans.md) | [Chinese (Traditional)](upper-zh-hant.md) | [English](upper.md) | [Japanese](upper-ja.md) | [Korean](upper-ko.md)

# 1-Y 的上界：$`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$（证明概要）

与 [lower.md](lower-zh-hans.md) 的下界合起来，得到以下不等式。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

作为 $`|\Pi^x_y\text{-}\mathsf{CA}_0|`$ 形式的上界，可以取 $`x = 2`$, $`y = 1`$。$`y = 0`$ 是下界。因此满足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的最大的 $`k`$ 是 $`0`$。

**状态。**

- 证明由序 $`P`$ 的构造（第 1 节）、引理 A'（第 3 节）、引理 C'（第 5 节）以及它们的结合（第 6 节）组成。
- 第 1 节的 $`|\text{1-Y}| \lt \mathrm{otp}(P)`$、引理 A'、引理 C' 以及结合已用 Lean 检验（[docs/plan.md](docs/plan-zh-hans.md)）。Lean 的定理 `OneYBounds.upperBound` 不带任何假设地得出目标不等式。
- 展开的良基性已在 [1y-wo-por](https://github.com/koteitan/1y-wo-por) 中用 Lean 证明（`Por.expansion_wellFounded`）。由于这是类型论中的证明，不能用于强度的上界，但作为第 1 节的外部事实使用没有问题。Lean 项目 import 并使用这个定理。
- Phyrion 认为 $`Z_3`$ 中的上界尚未确定（[1y-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-well-ordering-proof.md) 开头）。若本文的概要正确，就得到比它更强的上界。

语义层使用 1y-wo-por 的关系 $`R`$。1y-wo-por 直接沿用 Phyrion 的证明（[Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)）的组合层，把语义层替换为基于 patterns of resemblance 的关系，从而在 Lean 中证明了 1-Y 的良基性。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 与 $`|T|`$ 的定义如 [lower.md 第 1.4 节](lower-zh-hans.md#14-理论与证明论序数) 所述。$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定义见 [pi20-ca0-definition.md](pi20-ca0-definition-zh-hans.md)。

## 1. 证明的形式

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

**树与序。** 令 $`\mathcal T`$ 为以下有限序列 $`\sigma`$ 全体构成的树。

```math
\sigma = \bigl(D_0, (D_1, \pi_1), (D_2, \pi_2), \ldots\bigr) \quad (\text{有限序列})
```

每个 $`D_l`$ 是非空的图式（表示 1-Y 序列的山脉的有限图），$`l \ge 1`$ 的 $`\pi_l`$ 是作为步 $`(D_{l-1}, D_l)`$ 的证书而被检验器接受的对象（第 3 节）。$`P`$ 是把 $`\mathcal T`$ 的 Kleene–Brouwer 序转移到 $`\mathbb N`$ 上所得的序。不是 $`\mathcal T`$ 的编码的数，按数的大小排列在所有节点之下。

**外部事实。** 以下内容已在 Lean 的类型论中证明。

- $`P`$ 是由算术公式表示的递归线性序。
- 对非空序列 $`s`$ 与 $`N`$，若 $`s[N]`$ 非空，则步 $`(D(s), D(s[N]))`$ 有被接受的证书。这里 $`D(s)`$ 是 $`s`$ 的山脉的图式。
- 在生成的序列的集合 $`G`$ 中，若 $`t \lt_{\mathrm{lex}} s`$，则对某个 $`N`$ 有 $`t \le_{\mathrm{lex}} s[N]`$。这里用到展开的良基性。
- 由以上得 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$。

**其余部分。** 为了得到 $`\mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$，只需 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 证明 $`P`$ 的良基性 $`\mathrm{WO}(P)`$（关于集合的最小元原理）。由完备性定理，只需证明在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型 $`M`$ 中 $`\mathrm{WO}(P)`$ 成立。从 $`M`$ 中去掉类所得的结构 $`M_2`$ 是 $`Z_2`$ 的模型，而 $`\mathrm{WO}(P)`$ 在 $`M`$ 与 $`M_2`$ 中谈论的是相同的集合。于是证明以下两点。

- 引理 C'：$`M_2`$ 中存在满足供给语句 $`\mathsf S`$ 的集合（第 5 节）。
- 引理 A'：在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立（第 3 节）。

## 2. 语义层：1y-wo-por 的关系 R

定义如 1y-wo-por 的[设计笔记](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md)第 3 节所述。但层的下标写作 $`i`$, $`j`$。

**结构。** 高度为 $`\gamma`$、阶段为 $`(i,\eta) \in \mathbb N \times \mathrm{Ord}`$ 的结构定义如下。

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

**关系。**

```math
R(i,\eta,a,b) :\iff \eta \le a \lt b \ \land\ \mathfrak A^{a}_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^{b}_{i,\eta} .
```

右边是指：对阶段 $`(i,\eta)`$ 的语言的所有 $`\Sigma_1`$ 公式，以及所有小于 $`a`$ 的参数，两个结构中的真假一致。$`R`$ 由关于（上端 $`b`$、层 $`i`$、下标 $`\eta`$）的字典序的良基递归确定。定义所读取的 $`R`$ 的值，其键都更小。

**性质。** 1y-wo-por 证明了以下内容。

- 传递性、$`R(i,\eta,a,b) \Rightarrow a \lt b`$、弱化（若 $`\eta' \lt \eta`$ 且 $`R(i,\eta,p,q)`$，则 $`R(i,\eta',p,q)`$）。
- 有限反射：若有限图式的标签赋值 $`f`$ 满足对某个上端的要求，则存在表示该图式的标签赋值 $`f'`$，它在 $`\mathrm{cut}`$ 之下与 $`f`$ 一致，值全都小于 $`f(\mathrm{cut})`$，并且对上端 $`f(\mathrm{cut})`$ 满足同样的要求。
- 链：存在 $`c_0 \lt c_1 \lt \cdots \lt \omega_1`$，对所有 $`i`$ 与 $`r \le p \lt q`$ 满足 $`R(i, c_r, c_p, c_q)`$。

**链的构造方法。** 固定上端 $`\kappa`$，如下定义外围结构与好点。在 1y-wo-por 中 $`\kappa = \omega_1`$。

```math
\mathfrak B_\kappa = \bigl(\kappa;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}^\kappa_j)_{j \in \mathbb N}\bigr), \qquad \mathrm{Top}^\kappa_j(\xi,x) :\iff R(j,\xi,x,\kappa)
```

```math
\mathrm{Good}(\delta) :\iff \mathfrak B_\kappa{\restriction}\delta \preccurlyeq_{\Sigma_1} \mathfrak B_\kappa
```

1. 上端的绝对性：若 $`\mathrm{Good}(\delta)`$ 且 $`\delta \lt \kappa`$，则对所有 $`j`$ 与 $`\zeta, x \lt \delta`$ 有 $`R(j,\zeta,x,\delta) \iff R(j,\zeta,x,\kappa)`$。对 $`(j,\zeta)`$ 归纳证明。
2. 因此若 $`\delta \lt \delta'`$ 都满足 $`\mathrm{Good}`$，则对所有 $`i`$ 与 $`\eta \le \delta`$ 有 $`R(i,\eta,\delta,\delta')`$。
3. 对 $`\Sigma_1`$ 公式 $`\varphi`$ 与参数 $`\vec u`$，若 $`\mathfrak B_\kappa \models \varphi(\vec u)`$，令 $`h(\varphi,\vec u)`$ 为能取得见证的最小高度，否则令其为 $`0`$。令 $`\mathrm{next}(\gamma) = \max\bigl(\gamma, \sup_{\varphi, \vec u \lt \gamma} h(\varphi,\vec u)\bigr) + 1`$, $`\lambda(\gamma) = \sup_m \mathrm{next}^m(\gamma)`$。若 $`\lambda(\gamma) \lt \kappa`$，则 $`\mathrm{Good}(\lambda(\gamma))`$。
4. 令 $`c_0 = \lambda(0)`$, $`c_{n+1} = \lambda(c_n)`$。

3 中的 $`\lambda(\gamma) \lt \omega_1`$ 用到 $`\omega_1`$ 的正则性（选择公理）。引理 C' 中替换了这一部分。

## 3. 供给语句与引理 A'

**供给语句。** $`\mathsf S`$ 是以下命题。

> 存在集合 $`\alpha \subseteq \mathbb N`$、关系 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、序列 $`c : \mathbb N \to \alpha`$，满足以下条件。
>
> - (S1) $`\prec`$ 是传递的，并且与 $`\alpha`$ 相交的集合有 $`\prec`$ 的极小元。
> - (S2) 若 $`R(i,\eta,a,b)`$，则 $`a \prec b`$。若 $`\eta' \prec \eta`$ 且 $`R(i,\eta,p,q)`$，则 $`R(i,\eta',p,q)`$。
> - (S3) 对模型中的所有图式（大小可以是非标准的），有限反射成立。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$，并且对所有 $`i`$ 与 $`r \le p \lt q`$ 有 $`R(i, c_r, c_p, c_q)`$。

(S1) 是 $`\Pi^1_1`$ 的，其余是算术的，所以 $`\mathsf S`$ 是 $`\Sigma^1_2`$ 语句。在 ZFC 中，把第 2 节的 $`R`$ 与链限制到小于 $`\rho = \sup_n c_n`$ 的部分，就满足 $`\mathsf S`$。

**引理 A'。** 在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立。已用 Lean 检验。

*证明。*

**证书。** 1y-wo-por 的单步引理（展开后的图式也有末尾标签更小的表示）只使用标签结构的 4 个性质（传递性、由 $`R`$ 得 $`\prec`$、弱化、有限反射），不使用良基性。在以这 4 个性质为推理规则、以图式的边为假设的体系中，从符号项自由生成结构，则它满足这 4 个性质。对它应用单步引理，把所得的推导写下来，就是证书。证书是行的序列，每一行是 4 条规则之一的 1 次应用，或者是假设。检验器检查每一行的前提都在前面的行中，以及最后的事实的形式。这是算术谓词。Goucher 在 BMS（BM4）中使用了同样的方法。

**可靠性。** 在 $`Z_2 + \mathsf S`$ 的模型中，若有图式 $`D`$ 的表示 $`g`$ 以及步 $`(D, D')`$ 的被接受的证书，则存在 $`D'`$ 的表示 $`g'`$，其末尾标签按 $`\prec`$ 小于 $`g`$ 的末尾标签。证明是对行的归纳。证书的长度可以是非标准的。归纳假设是：存在从项到标签的函数 $`E`$（集合），使得到此为止各行的事实在 $`E`$ 下为真。在有限反射的行中出现新的项时，用 (S3) 取见证来扩展 $`E`$。

**最小元。** 设集合 $`X`$ 非空，且没有 $`P`$ 的最小元。

1. $`X`$ 不含不是 $`\mathcal T`$ 的编码的数。若含有，则其中最小的数就是 $`P`$ 的最小元。
2. 令 $`Q`$ 为这样的节点的集合：$`X`$ 的某个元素延长它，且 $`X`$ 的任何元素都不在它的左边。$`Q`$ 可以算术地定义。根属于 $`Q`$。$`Q`$ 的节点有属于 $`Q`$ 的子节点。取 $`X`$ 中真延长该节点的元素的下一项的最小值即可。
3. 令 $`Y`$ 为 $`Q`$ 的非根节点的最后一个图式的表示的末尾标签全体。$`Y`$ 的定义含有对表示（集合）的量化，但 $`Z_2`$ 的概括公理对所有公式成立。
4. 根的子节点的图式可以用 (S4) 的链表示，所以 $`Y`$ 非空。由可靠性，$`Y`$ 的每个元素都有按 $`\prec`$ 比它更小的 $`Y`$ 的元素。这与 (S1) 矛盾。 $`\square`$

不构造无穷路径。也不需要在模型中重新证明 1-Y 的组合层（约 29,000 行）。

## 4. 第三阶的 ATR

**引理 B。** 在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 中以下成立。设 $`\Lambda`$ 为类上的良序（例如 $`\omega \times \omega_1`$，序数用 WO 编码表示），$`\mathcal C`$ 为由实数编码给出的类结构。则存在唯一的层级 $`(\mathcal K_\tau)_{\tau \in \Lambda}`$，它在每个阶段取加入了此前所有谓词的结构的完全满足类。还可以在最后一个阶段之上再取一次满足类。

*概要。* 在高一层的类型中进行 $`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$ 的证明。

1. **单个阶段的满足类。** 复杂度至多为 $`d`$ 的部分满足类，由 $`\Pi^2_0`$ 概括公理与关于 $`d`$ 的集合归纳法可知存在且唯一。整体的满足类既可以写成“属于某个部分满足类”（$`\Sigma^2_1`$），也可以写成“属于所有部分满足类”（$`\Pi^2_1`$）。因此由 $`\Pi^2_1`$ 概括公理，它存在。
2. **唯一性。** 两个层级出现分歧的阶段的全体，由 $`\Pi^2_0`$ 概括公理构成一个类。取其最小元即得矛盾。
3. **存在性。** 层级存在的阶段的全体 $`F`$ 是 $`\Sigma^2_1`$ 的。其补集由 $`\Pi^2_1`$ 概括公理构成一个类。由于 WO 编码的类有最小元（用概括公理构造 $`\lbrace d : w{\upharpoonright}d \cong \text{某个类的元素} \rbrace`$），若补集非空，就能取到最小的阶段 $`\tau`$。由唯一性，小于 $`\tau`$ 的层级可以用 $`\Sigma^2_1 = \Pi^2_1`$ 的公式粘合起来，再利用 1 还能延伸到 $`\tau`$。这是矛盾。 $`\square`$

第 5 节中使用的是这样的情形：每个阶段是以前面的阶段为参数的 $`\Pi^2_0`$ 算子，不取满足类。在那里不需要 1。

## 5. 引理 C'

**引理 C'。** 从 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型 $`M`$ 中去掉类所得的结构 $`M_2`$ 中，存在满足 $`\mathsf S`$ 的集合。已用 Lean 检验。

在 $`M`$ 中考虑。可数序数用 WO 编码（实数）表示。令 $`\kappa`$ 为可数序数的全体（WO 编码的类）。既不使用选择公理，也不使用 $`L`$。

**R 的向下的一半。** 代替第 2 节的 $`R`$，使用其向下的一半 $`R^-`$。

- 层 $`i`$ 的询问 $`\Phi`$ 是由图式（大小与原子的序列）、切口 $`\mathrm{cut}`$、对上端的要求的序列组成的组。原子 $`(l,r,p,c)`$ 满足 $`r \le p \lt c`$。要求 $`(l,r,p)`$ 满足 $`l \le i`$, $`r \le p`$，且若 $`l = i`$ 则 $`r \lt \mathrm{cut}`$。
- 参数 $`f`$ 是给小于 $`\mathrm{cut}`$ 的列分配序数的函数。
- 称 $`\Phi`$ 关于 $`f`$ 在高度 $`\gamma`$ 成立（$`\mathrm{Sat}_\gamma(\Phi,f)`$），是指存在递增函数 $`g`$，它在小于 $`\mathrm{cut}`$ 处与 $`f`$ 一致，值全都小于 $`\gamma`$，并且对每个原子有 $`R^-(l, g(r), g(p), g(c))`$，对每个要求有 $`R^-(l, g(r), g(p), \gamma)`$。称 $`g`$ 为见证。

```math
R^-(i,\eta,x,y) :\iff \eta \le x \lt y \land \forall \Phi\, \forall f\, \bigl(\mathrm{Sat}_y(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)
```

这里 $`\Phi`$ 取遍层 $`i`$ 的询问，$`f`$ 取遍值小于 $`x`$、且层 $`i`$ 的要求 $`(i,r,p)`$ 的根 $`f(r)`$ 小于 $`\eta`$ 的参数。$`\mathrm{Sat}_\gamma`$ 是 $`\mathfrak A^\gamma_{i,\eta}`$ 的正存在公式（原子为 $`\mathrm{Rel}_l`$，要求为 $`\mathrm{Top}`$）。$`R^-(i,\eta,x,y)`$ 是把 $`\mathfrak A^x_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^y_{i,\eta}`$ 中从 $`y`$ 到 $`x`$ 的方向限制于这种形式的公式所得的关系。$`\mathrm{Sat}_y`$ 所读取的 $`R^-`$ 的值，按第 2 节的键的顺序都更小。

1. **可数高度的 R。** 在 WO 编码上，$`R^-`$ 由沿键的顺序的超限递归确定。每个阶段都是算术的，所以可以在 $`Z_2`$ 的模型中进行。(S1)–(S3) 对所有 $`Z_2`$ 模型的所有 WO 编码成立。到此为止已用 Lean 检验。初始段同构的编码上的 $`R^-`$ 经同构相互对应，所以可以把 $`R^-`$ 视为可数序数上的关系。

2. **引理 D（好点的链）。** 定义上端 $`\beta`$ 的好点为 $`\mathrm{Good}_\beta(\delta) :\iff \delta \lt \beta \land \forall i\ R^-(i,\delta,\delta,\beta)`$。若 $`\delta \lt \delta'`$ 都满足 $`\mathrm{Good}_\beta`$，则对所有 $`i`$ 与 $`\eta \le \delta`$ 有 $`R^-(i,\eta,\delta,\delta')`$。

   *证明。* 设 $`\Phi`$ 为层 $`i`$ 的询问，$`f`$ 为值小于 $`\delta`$、根小于 $`\eta`$ 的参数，取 $`\mathrm{Sat}_{\delta'}(\Phi,f)`$ 的见证 $`g`$。对 $`g`$ 的要求 $`(l,r,p)`$，有 $`R^-(l, g(r), g(p), \delta')`$。由此得出 $`R^-(l, g(r), g(p), \beta)`$。实际上，若层 $`l`$ 的询问在高度 $`\beta`$ 成立，则把它看作层 $`l+1`$ 的询问并使用 $`\mathrm{Good}_\beta(\delta')`$，它在高度 $`\delta'`$ 成立，再由 $`R^-(l, g(r), g(p), \delta')`$，它在高度 $`g(p)`$ 成立。因此 $`g`$ 是 $`\mathrm{Sat}_\beta(\Phi,f)`$ 的见证。由 $`\mathrm{Good}_\beta(\delta)`$，得 $`\mathrm{Sat}_\delta(\Phi,f)`$。 $`\square`$

   因此，$`\mathrm{Good}_\beta`$ 的点的递增序列满足 (S4)。

3. **上端谓词。** 用关于 $`(i,\eta) \in \mathbb N \times \kappa`$ 的字典序的递归定义 $`\mathrm{Top}_i(\eta,x)`$。

   $`\mathrm{Top}_i(\eta,x) :\iff \eta \le x \land \forall \Phi\ \forall f\ \bigl(\mathrm{Sat}_\kappa(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)`$

   $`\mathrm{Sat}_\kappa(\Phi,f)`$ 是指存在值为可数序数的见证 $`g`$，它以 $`\mathrm{Top}_l(g(r), g(p))`$ 满足要求。所读取的阶段 $`(l, g(r))`$ 都在 $`(i,\eta)`$ 之前。每个阶段都是以前面的阶段为参数的 $`\Pi^2_0`$ 算子，所以由引理 B，$`\mathrm{Top}`$ 作为类存在。以下把 $`R^-(i,\eta,x,\kappa)`$ 读作 $`\mathrm{Top}_i(\eta,x)`$，并令 $`\mathrm{Good}_\kappa(\delta) :\iff \forall i\ \mathrm{Top}_i(\delta,\delta)`$。

4. **引理 E（上端的替换）。** 设 $`\tau`$ 为可数序数或 $`\kappa`$，且 $`\nu \lt \tau`$。假设参数的值小于 $`\nu`$ 的询问若在高度 $`\tau`$ 成立，就能取到值小于 $`\nu`$ 的见证。则若 $`\eta \le x \lt \nu`$，有 $`R^-(i,\eta,x,\nu) \iff R^-(i,\eta,x,\tau)`$，并且 $`\mathrm{Good}_\tau(\nu)`$。

   *证明。* 对 $`(i,\eta)`$ 归纳证明等价。对层 $`i`$ 中根小于 $`\eta`$ 的询问，$`\mathrm{Sat}_\nu`$ 是指存在值小于 $`\nu`$、且以上端 $`\nu`$ 的 $`R^-`$ 满足要求的见证。由归纳假设，这与以上端 $`\tau`$ 的 $`R^-`$ 满足要求是一样的。由假设，这与 $`\mathrm{Sat}_\tau`$ 等价。因此 $`R^-(i,\eta,x,\nu)`$ 与 $`R^-(i,\eta,x,\tau)`$ 的定义一致。$`\mathrm{Good}_\tau(\nu)`$ 也可以把该等价用于要求，同样地证明。 $`\square`$

5. **名称。** 由以下操作构造的项的值称为名称。
   - 最小见证的高度 $`h_\tau(\Phi,f)`$：当 $`\mathrm{Sat}_\tau(\Phi,f)`$ 成立时，能取到值全都不超过 $`h`$ 的见证（要求的上端为 $`\tau`$）的最小的 $`h`$。$`\tau`$ 是 $`\kappa`$ 或项的值，$`f`$ 的值是项的值。
   - 下一个好点：大于项的值 $`\gamma`$ 的最小的 $`\mathrm{Good}_\tau`$ 的点。$`\tau`$ 是 $`\kappa`$ 或项的值。

   项用数编号，项的值由以 $`\mathrm{Top}`$ 为参数的 $`\Pi^2_0`$ 公式确定。最小的见证是序数，所以无需选择即可确定。名称的序（项的值的大小）由概括公理构成集合。若 $`f`$ 的值有名称，则这些名称的有限序列（在模型中有限）可以由概括公理与归纳法取得。

   **第一个空隙。** 存在没有名称的最小的可数序数 $`\nu_0`$。并且以下两者之一成立。
   - (a) 名称全都小于 $`\nu_0`$。
   - (b) 存在大于 $`\nu_0`$ 的最小名称 $`\nu_1`$，并且小于 $`\nu_1`$ 的名称只有小于 $`\nu_0`$ 的那些。

   存在没有名称的可数序数，是因为如果全都有名称，名称的序的序型（一个可数序数）就会大于它自身。Goucher 在 z2_eq_bm4 中为了不用选择公理构造 BM4 的种子，使用了同样的方法（[FirstGap.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Converse/FirstGap.lean) 中的 `firstGap` 与 `nextNamed`）。

6. **链。** 小于 $`\nu_0`$ 的序数都有名称。
   - 情形 (a)：令 $`\tau = \kappa`$, $`\beta = \nu_0`$。$`h_\kappa(\Phi,f)`$ 是名称，所以小于 $`\nu_0`$。由引理 E，$`\mathrm{Good}_\kappa(\nu_0)`$，并且对 $`\delta \lt \nu_0`$ 有 $`\mathrm{Good}_\kappa(\delta) \iff \mathrm{Good}_{\nu_0}(\delta)`$。
   - 情形 (b)：令 $`\tau = \beta = \nu_1`$。$`h = h_{\nu_1}(\Phi,f)`$ 是名称，且不超过高度 $`\nu_1`$ 的见证的值的最大值，所以小于 $`\nu_1`$。由 (b)，$`h`$ 小于 $`\nu_0`$。由引理 E，$`\mathrm{Good}_{\nu_1}(\nu_0)`$。

   两种情形下，$`\gamma \lt \nu_0`$ 的下一个 $`\mathrm{Good}_\tau`$ 的点都有名称，且不超过 $`\nu_0`$，所以小于 $`\nu_0`$，并且满足 $`\mathrm{Good}_\beta`$。因此 $`\mathrm{Good}_\beta`$ 的点在 $`\nu_0`$ 之下无界。令 $`c_0`$ 为最小的 $`\mathrm{Good}_\beta`$ 的点，$`c_{n+1}`$ 为大于 $`c_n`$ 的最小的 $`\mathrm{Good}_\beta`$ 的点。它由 $`\beta+1`$ 的 WO 编码上的 $`R^-`$ 算术地确定，所以 $`c`$ 是集合。

7. **S。** 令 $`\alpha`$ 为 $`\beta+1`$ 的 WO 编码的域，$`\prec`$ 为其序，$`R`$ 为其上的 $`R^-`$，$`c`$ 为 6 中的序列。(S1)–(S3) 由 1 得出。(S4) 由 6 与引理 D 得出。 $`\square`$

**不使用选择公理。** 1y-wo-por 在第 2 节的 3 中使用了 $`\omega_1`$ 的正则性（选择公理）。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ 没有类的选择公理，也不能证明 $`\omega_1`$ 的正则性。这是因为在 Feferman–Lévy 模型中 $`\omega_1`$ 的共尾数是 $`\omega`$，但其 $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ 满足所有的概括公理。这里用名称的第一个空隙代替闭包点。名称用数编号，最小的见证无需选择即可确定，所以既不需要选择公理，也不需要 $`L`$。

## 6. 结论

**定理（概要）。** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 证明 $`P`$ 的良基性。因此 $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$。

*证明。* 由引理 C' 与引理 A'，在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立。由完备性定理，存在推导。再结合第 1 节的外部事实。引理 C' 与这一结合已用 Lean 检验（`Supplied.lemmaC`、`OneYBounds.upperBound`）。 $`\square`$

**注。**

- 使用 $`\Pi^2_1`$ 概括公理的只有引理 B（第三阶的 ATR），而引理 C' 只在两个递归中使用引理 B。因此上界在第三阶 $`\mathsf{ATR}_0`$ 以及更弱的理论 $`T_{\mathrm{1Y}}`$ 中也成立。见第 7 节（已用 Lean 检验）。
- $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 不够。因为它是 $`Z_2`$ 的保守扩张，而 $`|Z_2| \lt |\text{1-Y}|`$。

## 7. $`Z_2`$ 与 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 之间

**$`k`$ 的边界。** 把 lower.md 的下界与这个上界合起来，得到

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的序列在 $`k = 0`$ 与 $`k = 1`$ 之间没有中间的级。因此以下成立。

- 满足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的 $`k`$ 只有 $`0`$。
- 满足 $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$ 的最小的 $`k`$ 是 $`1`$。
- 不存在使 $`|\Pi^2_k\text{-}\mathsf{CA}_0| = |\text{1-Y}|`$ 的 $`k`$。

**区间的宽度。** $`|Z_2|`$ 与 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ 之间的区间很宽。在低一层的类型中，对应于 $`\Pi^1_0\text{-}\mathsf{CA}_0 = \mathsf{ACA}_0`$ 与 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 之间。

| 理论 | 序数 |
|---|---|
| $`\mathsf{ACA}_0`$ | $`\varepsilon_0`$ |
| $`\mathsf{ACA}_0^+`$（图灵跃迁的 $`\omega`$ 次迭代） | $`\varphi_2(\varepsilon_0)`$ |
| $`\mathsf{ATR}_0`$ | $`\Gamma_0`$ |
| $`\mathsf{KP}\omega`$, $`\mathsf{ID}_1`$ | $`\psi_0(\varepsilon_{\Omega+1})`$ |
| $`\Pi^1_1\text{-}\mathsf{CA}_0`$ | $`\psi_0(\Omega_\omega)`$ |

在 BMS 中，这个区间相当于全体 2 行矩阵（从 $`(0,0)(1,1)`$ 到 $`(0,0,0)(1,1,1)`$）。在高一层的类型中，同样形式的理论也排列在 $`Z_2`$ 与 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 之间。

- 在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加上“全体实数的满足类存在”的理论。它证明 $`\mathrm{Con}(Z_2)`$。
- 第三阶的 $`\mathsf{ATR}_0`$（引理 B 的超限递归）。

**1-Y 的位置。** 引理 C' 只在两个递归中使用引理 B。第一个沿着长度为 $`\omega_1 \cdot \omega`$ 的序（层，以及每层内的可数序数）构造上端谓词 $`\mathrm{Top}`$。第二个构造名称的值的类 $`\mathrm{VC}`$，并以 $`\mathrm{Top}`$ 为参数。名称的值只读取编号更小的名称的值，因此第二个递归沿着名称编号的序，其长度为 $`\omega`$（`Val.stageVal_local`）。证明的其余部分只使用 $`\Pi^2_0`$ 概括公理。于是使用以下公理。

**递归公理。** 设 $`\lhd`$ 与 $`\theta`$ 为 $`\Pi^2_0`$ 公式，可以含有参数。$`X \lhd Y`$ 是集合上的关系，$`\theta(H, X)`$ 含有类变量 $`H`$ 与集合变量 $`X`$。$`\mathrm{Rec}(\lhd, \theta)`$ 对参数的所有值陈述以下内容。假设

1. $`\lhd`$ 是传递的；
2. 每个非空类都有 $`\lhd`$ 极小元；
3. $`\theta(H, X)`$ 是否成立，只取决于满足 $`Y \lhd X`$ 的集合 $`Y`$ 中哪些属于 $`H`$。

则存在类 $`H`$，使得对所有集合 $`X`$ 有 $`X \in H \leftrightarrow \theta(H, X)`$。

定义以下两个理论。$`\lhd_{\mathrm{Top}}`$ 是 $`\mathrm{Top}`$ 的递归的序，$`\lhd_{\mathrm{layer}}`$ 是只比较层的序（对 $`\mathrm{VC}`$ 而言比较名称的编号）。$`\theta_{\mathrm{Top}}`$、$`\theta_{\mathrm{VC}}`$ 是 $`\mathrm{Top}`$ 与 $`\mathrm{VC}`$ 的阶段。$`\mathrm{Top}`$ 的阶段 $`\theta^{\le b}_{\mathrm{Top}}(H, X)`$ 带有数参数 $`b`$，表示“$`X`$ 的层高于 $`b`$，或 $`\theta_{\mathrm{Top}}(H, X)`$”。它的解在 $`b`$ 及以下的层上与 $`\mathrm{Top}`$ 一致，并包含更高层的所有集合。

```math
\begin{aligned}
\mathsf{ATR}^3_0 &= \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd, \theta) : \lhd, \theta \text{ 是 } \Pi^2_0 \text{ 公式} \rbrace ,\cr
T_{\mathrm{1Y}} &= \Pi^2_0\text{-}\mathsf{CA}_0 + \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le b}_{\mathrm{Top}}) + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
\end{aligned}
```

$`\mathsf{ATR}^3_0`$ 是把引理 B 形式的第三阶 $`\mathsf{ATR}_0`$ 限制于不取满足类的 $`\Pi^2_0`$ 算子的理论。$`T_{\mathrm{1Y}}`$ 是只含引理 C' 所用的两个递归的子理论。

**定理（已用 Lean 检验）。**

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

这里 $`|T|`$ 按 [lower.md 第 1.4 节](lower-zh-hans.md#14-理论与证明论序数) 定义。三个理论在第三阶算术的标准模型中为真，所以该定义中的序是良序。

*证明。*

1. 在 $`T_{\mathrm{1Y}}`$ 的所有模型中引理 C' 成立（`Supplied.lemmaC_rec`、`Weak.lemmaC_1Y`）。与第 6 节相同，$`T_{\mathrm{1Y}}`$ 推导出 $`\mathrm{WO}(P)`$，且 $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |T_{\mathrm{1Y}}|`$（`Weak.oneY_lt_pto1Y`）。
2. $`T_{\mathrm{1Y}}`$ 的公理都是 $`\mathsf{ATR}^3_0`$ 的公理（`Weak.pto1Y_le_ptoATR`）。
3. 由引理 B，$`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型都是 $`\mathsf{ATR}^3_0`$ 的模型（`ClassRec.recFix_of_one`、`Weak.models_of_one`）。由完备性定理，$`\mathsf{ATR}^3_0`$ 的定理都是 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的定理（`Weak.ptoATR_le_pto₃`）。 $`\square`$

两个 $`\le`$ 是否为严格不等号，未经检验。

**层的限制。** 引理 A' 只在其证明的第 4 步使用 (S4)，用来表示根的子节点的第一个图式。那里起作用的只有该图式的原子的层。令 $`\mathsf S_L`$ 为把 (S4) 限制于层 $`i \lt L`$ 的 $`\mathsf S`$。令 $`P_L`$ 为这样的 $`P`$：只有当路径的第一个图式的原子全都位于低于 $`L`$ 的层时，才把编码视为节点。其余的数按 $`\mathbb N`$ 的顺序排在最前面。

- $`P_L`$ 的引理 A'：在 $`Z_2 + \mathsf S_L`$ 的所有模型中 $`\mathrm{WO}(P_L)`$ 成立（`Minimum.minimumL`）。$`P`$ 的引理 A' 只需对所有 $`L`$ 的 $`\mathsf S_L`$（`Minimum.minimum_all`）。
- $`\mathsf S_L`$ 的引理 C' 只在 $`L`$ 及以下的层读取 $`\mathrm{Top}`$。因此对 $`\mathrm{Top}`$ 只需递归 $`\mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}})`$。在 $`L`$ 及以下的层上，此递归的长度为 $`\omega_1 \cdot (L+1)`$（`Supplied.lemmaC_rec`）。$`\mathrm{VC}`$ 的递归不变。
- 在 $`P`$ 中，节点的后代保持该节点的第一个图式。令 $`L(m)`$ 为种子 $`(1, m+1)`$ 的图式的原子的层的上界。则 $`(1, m+1)`$ 在 1-Y 中的秩小于 $`\mathrm{otp}(P_{L(m)})`$（`Layer.typein_seed_lt_type`）。

定义如下，其中 $`L`$ 是数词。

```math
T_{\lt\omega} = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}}) : L \in \mathbb N \rbrace + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
```

**定理（已用 Lean 检验）。**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}| .
```

*证明。*

1. 由以上三点，$`T_{\lt\omega}`$ 对每个 $`L`$ 导出 $`\mathrm{WO}(P_L)`$。种子在 1-Y 中共尾，所以 $`|\text{1-Y}| = \sup_m (\mathrm{rank}((1,m+1)) + 1) \le \sup_L \mathrm{otp}(P_L) \le |T_{\lt\omega}|`$（`Weak.oneY_le_ptoOmega`）。
2. 在 $`T_{\mathrm{1Y}}`$ 的模型中，取 $`b = L`$ 的 $`\theta^{\le b}_{\mathrm{Top}}`$ 的递归就是 $`\theta^{\le L}_{\mathrm{Top}}`$ 的递归。因此 $`T_{\mathrm{1Y}}`$ 的所有模型都是 $`T_{\lt\omega}`$ 的模型（`Weak.models_omega`、`Weak.ptoOmega_le_pto1Y`）。$`\square`$

第 1 步只得到 $`\le`$：单个 $`L`$ 对 $`P`$ 不够，且 $`\mathrm{otp}(P_L)`$ 是否超过 $`|\text{1-Y}|`$ 尚不清楚。$`\mathrm{VC}`$ 的递归长度为 $`\omega`$。因此 $`T_{\lt\omega}`$ 的每个递归都短于 $`\omega_1 \cdot \omega`$。

移到低一层的类型时，$`\omega_1`$ 对应于 $`\omega`$。于是 $`T_{\mathrm{1Y}}`$ 对应于把图灵跃迁迭代长度 $`\omega \cdot \omega = \omega^2`$、再迭代长度 $`\omega`$ 的理论（第二次以第一次为参数）。它高于 $`\mathsf{ACA}_0^+`$，低于 $`\mathsf{ATR}_0`$。由这一对应，可以推测 1-Y 位于区间 $`(|Z_2|, |\Pi^2_1\text{-}\mathsf{CA}_0|)`$ 的较低处。这是推测，不是证明。

在同一对应下，$`T_{\lt\omega}`$ 对应于这样的理论：对每个 $`L`$ 把图灵跃迁迭代长度 $`\omega \cdot (L+1)`$，再以它为参数进行长度 $`\omega`$ 的迭代。这些迭代在 $`\mathsf{ACA}_0^+`$ 中可以进行。下面在三阶中精确地叙述这一点。

**长度为 $`\omega_1`$ 的递归。** 对数 $`c`$，在编码的组上定义序 $`\lhd^c_{\omega_1}`$：若 $`Y`$ 的层低于 $`c`$ 而 $`X`$ 的层不低于 $`c`$，或两者的层都不低于 $`c`$ 且 $`Y`$ 的序数小于 $`X`$ 的序数，则 $`Y \lhd^c_{\omega_1} X`$。低于 $`c`$ 的层的组在最底部构成一块。在其上，序依照可数序数，因此长度为 $`1 + \omega_1 = \omega_1`$。定义

```math
\Pi^2_0\text{-}\mathsf{CA}_0^+ = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd^c_{\omega_1}, \theta), \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta) : \theta \text{ 是 } \Pi^2_0 \text{ 公式} \rbrace .
```

这里 $`c`$ 是递归的参数。移到低一层的类型时，$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 对应于在 $`\mathsf{ACA}_0`$ 上加入长度为 $`\omega`$ 的算术递归的理论，它与 $`\mathsf{ACA}_0^+`$ 等价。

**定理（已用 Lean 检验）。**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0| .
```

*证明。*

1. 设 $`T'`$ 是对层低于 $`c`$ 的所有 $`X`$ 满足 $`X \in T' \leftrightarrow \theta_{\mathrm{Top}}(T', X)`$ 的类。令阶段 $`\theta(H, X)`$ 在 $`X`$ 的层低于 $`c`$ 时为 $`X \in T'`$，否则为 $`\theta^{\le c}_{\mathrm{Top}}(H, X)`$。在层 $`c`$ 上，$`\theta_{\mathrm{Top}}`$ 只读取更低的层和层 $`c`$ 中更小的序数，它们在 $`\lhd^c_{\omega_1}`$ 中都在下方。因此 $`\mathrm{Rec}(\lhd^c_{\omega_1}, \theta)`$ 适用，其解就是 $`\theta^{\le c}_{\mathrm{Top}}`$ 的递归的解（`Plus.step`）。
2. 从没有低于 $`c`$ 的层的 $`c = 0`$ 开始，使用第 1 步 $`L+1`$ 次。由此对每个数词 $`L`$ 得到 $`\theta^{\le L}_{\mathrm{Top}}`$ 的递归（`Plus.exists_topL`）。$`\mathrm{VC}`$ 的递归是 $`\mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta)`$ 的一个实例。因此 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的每个模型都是 $`T_{\lt\omega}`$ 的模型（`Plus.models_omega`、`Plus.ptoOmega_le_ptoPlus`）。
3. $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的公理是 $`\mathsf{ATR}^3_0`$ 的公理（`Plus.ptoPlus_le_ptoATR`）。$`\square`$

因此上界达到了 $`\mathsf{ACA}_0^+`$ 在三阶中的类似物。前两个 $`\le`$ 是否严格，以及 $`|\Pi^2_0\text{-}\mathsf{CA}_0^+|`$ 的值，尚不清楚。

## 8. 未检验之处

| 项目 | 内容 |
|---|---|
| 引理 B 的一般形式 | 取满足类的形式只是概要。第 5 节中使用的形式（不取满足类的情形）已用 Lean 检验（`ClassRec.exists_fix`） |
| 第 7 节 | 未检验 $`\lvert T_{\mathrm{1Y}}\rvert \lt \lvert\mathsf{ATR}^3_0\rvert`$ 与 $`\lvert\mathsf{ATR}^3_0\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ 是否成立。未计算 $`\lvert T_{\mathrm{1Y}}\rvert`$ 与 $`\lvert\mathsf{ATR}^3_0\rvert`$ 的值。也未检验 $`\lvert T_{\lt\omega}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ 与 $`\lvert T_{\lt\omega}\rvert \lt \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ 是否成立、$`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ 与 $`\lvert T_{\mathrm{1Y}}\rvert`$ 的大小关系，以及 $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ 的值 |
