[← Back](README-zh-hant.md) | [Chinese (Simplified)](upper-zh-hans.md) | [Chinese (Traditional)](upper-zh-hant.md) | [English](upper.md) | [Japanese](upper-ja.md) | [Korean](upper-ko.md)

# 1-Y 的上界：$`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$（證明概要）

與 [lower.md](lower-zh-hant.md) 的下界合併，得到以下不等式。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

作為 $`|\Pi^x_y\text{-}\mathsf{CA}_0|`$ 形式的上界，可以取 $`x = 2`$, $`y = 1`$。$`y = 0`$ 是下界。因此滿足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的最大 $`k`$ 是 $`0`$。

**狀態.**

- 證明由序 $`P`$ 的構造（第 1 節）、引理 A'（第 3 節）、引理 C'（第 5 節），以及它們的結合（第 6 節）組成。
- 第 1 節的 $`|\text{1-Y}| \lt \mathrm{otp}(P)`$、引理 A'、引理 C'、結合，已用 Lean 檢驗（[docs/plan.md](docs/plan-zh-hant.md)）。Lean 的定理 `OneYBounds.upperBound` 在沒有任何假設的情況下得出目標不等式。
- 展開的良基性已在 [1y-wo-por](https://github.com/koteitan/1y-wo-por) 中用 Lean 證明（`Por.expansion_wellFounded`）。由於這是型別論中的證明，不能用於強度的上界，但作為第 1 節的外部事實使用沒有問題。Lean 專案 import 並使用此定理。
- Phyrion 將 $`Z_3`$ 中的上界視為未確定（[1y-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-well-ordering-proof.md) 開頭）。若本文的概要正確，則會成為比它更強的上界。

語意層使用 1y-wo-por 的關係 $`R`$。1y-wo-por 直接使用 Phyrion 的證明（[Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)）的組合層，把語意層換成基於 patterns of resemblance 的關係，用 Lean 證明了 1-Y 的良基性。$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 與 $`|T|`$ 的定義如 [lower.md 第 1.4 節](lower-zh-hant.md#14-理論與證明論序數) 所述。$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定義見 [pi20-ca0-definition.md](pi20-ca0-definition-zh-hant.md)。

## 1. 證明的形式

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

**樹與序.** 令 $`\mathcal T`$ 為以下有限序列 $`\sigma`$ 全體所成的樹。

```math
\sigma = \bigl(D_0, (D_1, \pi_1), (D_2, \pi_2), \ldots\bigr) \quad (\text{有限序列})
```

每個 $`D_l`$ 是非空的圖式（表示 1-Y 序列之山的有限圖），$`l \ge 1`$ 的 $`\pi_l`$ 是作為步 $`(D_{l-1}, D_l)`$ 的證書而被檢查器接受者（第 3 節）。$`P`$ 是把 $`\mathcal T`$ 的 Kleene–Brouwer 序轉移到 $`\mathbb N`$ 上所得的序。非 $`\mathcal T`$ 之編碼的數，全部放在所有節點之下，依數的大小排列。

**外部事實.** 以下已在 Lean 的型別論中證明。

- $`P`$ 是以算術公式表示的遞迴線性序。
- 對非空序列 $`s`$ 與 $`N`$，若 $`s[N]`$ 非空，則步 $`(D(s), D(s[N]))`$ 有被接受的證書。其中 $`D(s)`$ 是 $`s`$ 之山的圖式。
- 在所生成序列的集合 $`G`$ 中，若 $`t \lt_{\mathrm{lex}} s`$，則對某個 $`N`$ 有 $`t \le_{\mathrm{lex}} s[N]`$。這裡使用展開的良基性。
- 由以上可得 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$。

**剩餘部分.** 要得到 $`\mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$，只需 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 證明 $`P`$ 的良基性 $`\mathrm{WO}(P)`$（關於集合的最小元原理）即可。由完備性定理，只需證明在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型 $`M`$ 中 $`\mathrm{WO}(P)`$ 成立。從 $`M`$ 去除類所得的結構 $`M_2`$ 是 $`Z_2`$ 的模型，且 $`\mathrm{WO}(P)`$ 在 $`M`$ 與 $`M_2`$ 中談論的是相同的集合。因此證明以下兩點。

- 引理 C'：$`M_2`$ 中存在滿足供給語句 $`\mathsf S`$ 的集合（第 5 節）。
- 引理 A'：在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立（第 3 節）。

## 2. 語意層：1y-wo-por 的關係 R

定義如 1y-wo-por 的[設計筆記](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md)第 3 節所述。但層的下標寫成 $`i`$, $`j`$。

**結構.** 以下定義高度 $`\gamma`$、階段 $`(i,\eta) \in \mathbb N \times \mathrm{Ord}`$ 的結構。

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

**關係.**

```math
R(i,\eta,a,b) :\iff \eta \le a \lt b \ \land\ \mathfrak A^{a}_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^{b}_{i,\eta} .
```

右邊是指：對於階段 $`(i,\eta)`$ 之語言的所有 $`\Sigma_1`$ 公式，以及所有小於 $`a`$ 的參數，兩個結構中的真假一致。$`R`$ 由按（上端 $`b`$、層 $`i`$、下標 $`\eta`$）之字典序的良基遞迴決定。定義所讀取的 $`R`$ 的值，其鍵都比較小。

**性質.** 1y-wo-por 證明了以下各點。

- 遞移性、$`R(i,\eta,a,b) \Rightarrow a \lt b`$、弱化（若 $`\eta' \lt \eta`$ 且 $`R(i,\eta,p,q)`$，則 $`R(i,\eta',p,q)`$）。
- 有限反射：若有限圖式的標記 $`f`$ 滿足對某個上端的要求，則存在表示該圖式的標記 $`f'`$，它在 $`\mathrm{cut}`$ 之下與 $`f`$ 一致，值全都小於 $`f(\mathrm{cut})`$，並對上端 $`f(\mathrm{cut})`$ 滿足相同的要求。
- 鏈：某個 $`c_0 \lt c_1 \lt \cdots \lt \omega_1`$，對所有 $`i`$ 與 $`r \le p \lt q`$ 滿足 $`R(i, c_r, c_p, c_q)`$。

**鏈的構造.** 固定上端 $`\kappa`$，以下定義周圍的結構與好點。在 1y-wo-por 中 $`\kappa = \omega_1`$。

```math
\mathfrak B_\kappa = \bigl(\kappa;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}^\kappa_j)_{j \in \mathbb N}\bigr), \qquad \mathrm{Top}^\kappa_j(\xi,x) :\iff R(j,\xi,x,\kappa)
```

```math
\mathrm{Good}(\delta) :\iff \mathfrak B_\kappa{\restriction}\delta \preccurlyeq_{\Sigma_1} \mathfrak B_\kappa
```

1. 上端的絕對性：若 $`\mathrm{Good}(\delta)`$ 且 $`\delta \lt \kappa`$，則對所有 $`j`$ 與 $`\zeta, x \lt \delta`$，$`R(j,\zeta,x,\delta) \iff R(j,\zeta,x,\kappa)`$。對 $`(j,\zeta)`$ 做歸納證明。
2. 因此若 $`\delta \lt \delta'`$ 都是 $`\mathrm{Good}`$，則對所有 $`i`$ 與 $`\eta \le \delta`$ 有 $`R(i,\eta,\delta,\delta')`$。
3. 對 $`\Sigma_1`$ 公式 $`\varphi`$ 與參數 $`\vec u`$，若 $`\mathfrak B_\kappa \models \varphi(\vec u)`$，令 $`h(\varphi,\vec u)`$ 為可取得見證的最小高度，否則令其為 $`0`$。令 $`\mathrm{next}(\gamma) = \max\bigl(\gamma, \sup_{\varphi, \vec u \lt \gamma} h(\varphi,\vec u)\bigr) + 1`$, $`\lambda(\gamma) = \sup_m \mathrm{next}^m(\gamma)`$。若 $`\lambda(\gamma) \lt \kappa`$，則 $`\mathrm{Good}(\lambda(\gamma))`$。
4. 令 $`c_0 = \lambda(0)`$, $`c_{n+1} = \lambda(c_n)`$。

第 3 點中的 $`\lambda(\gamma) \lt \omega_1`$ 使用了 $`\omega_1`$ 的正則性（選擇公理）。在引理 C' 中替換這一部分。

## 3. 供給語句與引理 A'

**供給語句.** $`\mathsf S`$ 是以下主張。

> 存在集合 $`\alpha \subseteq \mathbb N`$、關係 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、序列 $`c : \mathbb N \to \alpha`$，滿足以下條件。
>
> - (S1) $`\prec`$ 是遞移的，且與 $`\alpha`$ 相交的集合有 $`\prec`$ 的極小元。
> - (S2) 若 $`R(i,\eta,a,b)`$，則 $`a \prec b`$。若 $`\eta' \prec \eta`$ 且 $`R(i,\eta,p,q)`$，則 $`R(i,\eta',p,q)`$。
> - (S3) 對模型中的所有圖式（大小可以是非標準的），有限反射成立。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$，且對所有 $`i`$ 與 $`r \le p \lt q`$ 有 $`R(i, c_r, c_p, c_q)`$。

(S1) 是 $`\Pi^1_1`$，其餘是算術的，因此 $`\mathsf S`$ 是 $`\Sigma^1_2`$ 語句。在 ZFC 中，把第 2 節的 $`R`$ 與鏈限制到小於 $`\rho = \sup_n c_n`$ 的部分所得者滿足 $`\mathsf S`$。

**引理 A'.** 在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立。已用 Lean 檢驗。

*證明.*

**證書.** 1y-wo-por 的單步引理（展開後的圖式也有末尾標籤較小的表示）只使用標籤結構的 4 個性質（遞移性、由 $`R`$ 得 $`\prec`$、弱化、有限反射），不使用良基性。在以這 4 個性質為推論規則、以圖式的邊為假設的體系中，從符號的項自由生成結構，該結構滿足這 4 個性質。對它應用單步引理，把所得的推導寫出來的就是證書。證書是行的序列，每一行是 4 個規則之一的一次應用，或是假設。檢查器檢查每一行的前提是否出現在前面的行中，以及最後事實的形式。這是算術謂詞。Goucher 在 BMS（BM4）中使用了相同的方法。

**健全性.** 在 $`Z_2 + \mathsf S`$ 的模型中，若有圖式 $`D`$ 的表示 $`g`$，以及步 $`(D, D')`$ 的被接受證書，則存在 $`D'`$ 的表示 $`g'`$，其末尾標籤按 $`\prec`$ 小於 $`g`$ 的末尾標籤。證明是對行做歸納。證書的長度可以是非標準的。歸納假設是：存在從項到標籤的函數 $`E`$（集合），使得到目前為止各行的事實在 $`E`$ 下為真。若在有限反射的行中出現新的項，就用 (S3) 取得見證來擴充 $`E`$。

**最小元.** 假設集合 $`X`$ 非空，且沒有 $`P`$ 的最小元。

1. $`X`$ 不含非 $`\mathcal T`$ 之編碼的數。若含有，則其中最小的數就是 $`P`$ 的最小元。
2. 令 $`Q`$ 為這樣的節點的集合：$`X`$ 的某個元素延伸它，且 $`X`$ 中沒有任何元素在它的左邊。$`Q`$ 可算術地定義。根屬於 $`Q`$。$`Q`$ 的節點有屬於 $`Q`$ 的子節點。取 $`X`$ 中真延伸該節點之元素的下一項的最小值即可。
3. 令 $`Y`$ 為 $`Q`$ 中非根節點之最後圖式的表示的末尾標籤全體。$`Y`$ 的定義含有對表示（集合）的量化，但 $`Z_2`$ 的概括公理對所有公式都成立。
4. 根之子節點的圖式可以用 (S4) 的鏈表示，因此 $`Y`$ 非空。由健全性，$`Y`$ 的每個元素都有按 $`\prec`$ 比它小的 $`Y`$ 的元素。這與 (S1) 矛盾。 $`\square`$

不構造無限路徑。也不需要在模型中重新證明 1-Y 的組合層（約 29,000 行）。

## 4. 第三階的 ATR

**引理 B.** 在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 中以下成立。令 $`\Lambda`$ 為類上的良序（例如 $`\omega \times \omega_1`$，序數以 WO 編碼表示），$`\mathcal C`$ 為以實數的編碼給出的類結構。此時，恰好存在一個階層 $`(\mathcal K_\tau)_{\tau \in \Lambda}`$，它在每個階段取「加入了此前之謂詞的結構」的完全滿足類。也可以在最後的階段之上再取一次滿足類。

*概要.* 在高一階的型中進行 $`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$ 的證明。

1. **單一階段的滿足類.** 複雜度至多為 $`d`$ 的部分滿足類，由 $`\Pi^2_0`$ 概括公理與對 $`d`$ 的集合歸納法而存在且唯一。整體的滿足類既可寫成「屬於某個部分滿足類」（$`\Sigma^2_1`$），也可寫成「屬於所有部分滿足類」（$`\Pi^2_1`$）。因此由 $`\Pi^2_1`$ 概括公理而存在。
2. **唯一性.** 兩個階層發生分歧的階段之集合，由 $`\Pi^2_0`$ 概括公理成為類。取其最小元則導致矛盾。
3. **存在性.** 階層存在的階段之集合 $`F`$ 是 $`\Sigma^2_1`$。其補集由 $`\Pi^2_1`$ 概括公理成為類。由於 WO 編碼的類有最小元（以概括公理構造 $`\lbrace d : w{\upharpoonright}d \cong \text{某個類的元素} \rbrace`$），若補集非空，可以取得最小的階段 $`\tau`$。小於 $`\tau`$ 的階層由唯一性可用 $`\Sigma^2_1 = \Pi^2_1`$ 的式子拼接起來，並利用 1 也可延伸到 $`\tau`$。這是矛盾。 $`\square`$

第 5 節所使用的，是每個階段為以前一階段為參數的 $`\Pi^2_0`$ 算子、且不取滿足類的情形。在該情形下不需要 1。

## 5. 引理 C'

**引理 C'.** 從 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型 $`M`$ 去除類所得的結構 $`M_2`$ 中，存在滿足 $`\mathsf S`$ 的集合。已用 Lean 檢驗。

在 $`M`$ 中考慮。可數序數以 WO 編碼（實數）表示。令 $`\kappa`$ 為全體可數序數（WO 編碼的類）。既不使用選擇公理，也不使用 $`L`$。

**R 的向下的一半.** 不使用第 2 節的 $`R`$，而是使用其向下的一半 $`R^-`$。

- 層 $`i`$ 的查詢 $`\Phi`$ 是圖式（大小與原子的序列）、切點 $`\mathrm{cut}`$、對上端之要求的序列三者的組。原子 $`(l,r,p,c)`$ 滿足 $`r \le p \lt c`$。要求 $`(l,r,p)`$ 滿足 $`l \le i`$, $`r \le p`$，且若 $`l = i`$ 則 $`r \lt \mathrm{cut}`$。
- 參數 $`f`$ 是對編號小於 $`\mathrm{cut}`$ 的行指派序數的函數。
- $`\Phi`$ 對 $`f`$ 在高度 $`\gamma`$ 成立（$`\mathrm{Sat}_\gamma(\Phi,f)`$），是指存在一個遞增函數 $`g`$，它在 $`\mathrm{cut}`$ 之前與 $`f`$ 一致，值全都小於 $`\gamma`$，且對每個原子有 $`R^-(l, g(r), g(p), g(c))`$，對每個要求有 $`R^-(l, g(r), g(p), \gamma)`$。稱 $`g`$ 為見證。

```math
R^-(i,\eta,x,y) :\iff \eta \le x \lt y \land \forall \Phi\, \forall f\, \bigl(\mathrm{Sat}_y(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)
```

其中 $`\Phi`$ 遍歷層 $`i`$ 的查詢，$`f`$ 遍歷值小於 $`x`$、且層 $`i`$ 之要求 $`(i,r,p)`$ 的根 $`f(r)`$ 小於 $`\eta`$ 的參數。$`\mathrm{Sat}_\gamma`$ 是 $`\mathfrak A^\gamma_{i,\eta}`$ 的正存在公式（原子為 $`\mathrm{Rel}_l`$，要求為 $`\mathrm{Top}`$）。$`R^-(i,\eta,x,y)`$ 是把 $`\mathfrak A^x_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^y_{i,\eta}`$ 之中從 $`y`$ 到 $`x`$ 的方向，限制於這種形式的公式所得者。$`\mathrm{Sat}_y`$ 所讀取的 $`R^-`$ 的值，按第 2 節的鍵的順序都比較小。

1. **可數高度的 R.** 在 WO 編碼上，$`R^-`$ 由沿著鍵之順序的超限遞迴決定。每個階段都是算術的，因此可以在 $`Z_2`$ 的模型中進行。(S1)–(S3) 對所有 $`Z_2`$ 模型的所有 WO 編碼都成立。到此為止已用 Lean 檢驗。初始段同構的編碼上的 $`R^-`$ 可透過同構互相轉移，因此可以把 $`R^-`$ 視為可數序數上的關係。

2. **引理 D（好點的鏈）.** 令上端 $`\beta`$ 的好點為 $`\mathrm{Good}_\beta(\delta) :\iff \delta \lt \beta \land \forall i\ R^-(i,\delta,\delta,\beta)`$。若 $`\delta \lt \delta'`$ 都是 $`\mathrm{Good}_\beta`$，則對所有 $`i`$ 與 $`\eta \le \delta`$ 有 $`R^-(i,\eta,\delta,\delta')`$。

   *證明.* 令 $`\Phi`$ 為層 $`i`$ 的查詢，$`f`$ 為值小於 $`\delta`$、根小於 $`\eta`$ 的參數，取 $`\mathrm{Sat}_{\delta'}(\Phi,f)`$ 的見證 $`g`$。對 $`g`$ 的要求 $`(l,r,p)`$，有 $`R^-(l, g(r), g(p), \delta')`$。由此得出 $`R^-(l, g(r), g(p), \beta)`$。實際上，若層 $`l`$ 的查詢在高度 $`\beta`$ 成立，則把它視為層 $`l+1`$ 的查詢並使用 $`\mathrm{Good}_\beta(\delta')`$，它就在高度 $`\delta'`$ 成立，再由 $`R^-(l, g(r), g(p), \delta')`$，它在高度 $`g(p)`$ 成立。因此 $`g`$ 是 $`\mathrm{Sat}_\beta(\Phi,f)`$ 的見證。由 $`\mathrm{Good}_\beta(\delta)`$ 得 $`\mathrm{Sat}_\delta(\Phi,f)`$。 $`\square`$

   因此，$`\mathrm{Good}_\beta`$ 之點的遞增序列滿足 (S4)。

3. **上端謂詞.** 以按 $`(i,\eta) \in \mathbb N \times \kappa`$ 之字典序的遞迴定義 $`\mathrm{Top}_i(\eta,x)`$。

   $`\mathrm{Top}_i(\eta,x) :\iff \eta \le x \land \forall \Phi\ \forall f\ \bigl(\mathrm{Sat}_\kappa(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)`$

   $`\mathrm{Sat}_\kappa(\Phi,f)`$ 是指存在值為可數序數的見證 $`g`$，以 $`\mathrm{Top}_l(g(r), g(p))`$ 滿足要求。所讀取的階段 $`(l, g(r))`$ 都在 $`(i,\eta)`$ 之前。每個階段都是以前面的階段為參數的 $`\Pi^2_0`$ 算子，因此由引理 B，$`\mathrm{Top}`$ 作為類存在。以下把 $`R^-(i,\eta,x,\kappa)`$ 讀作 $`\mathrm{Top}_i(\eta,x)`$，並令 $`\mathrm{Good}_\kappa(\delta) :\iff \forall i\ \mathrm{Top}_i(\delta,\delta)`$。

4. **引理 E（上端的替換）.** 令 $`\tau`$ 為可數序數或 $`\kappa`$，且 $`\nu \lt \tau`$。假設：若參數之值小於 $`\nu`$ 的查詢在高度 $`\tau`$ 成立，則可以取得值小於 $`\nu`$ 的見證。此時，若 $`\eta \le x \lt \nu`$，則 $`R^-(i,\eta,x,\nu) \iff R^-(i,\eta,x,\tau)`$，且 $`\mathrm{Good}_\tau(\nu)`$。

   *證明.* 等價性對 $`(i,\eta)`$ 做歸納證明。對於層 $`i`$ 中根小於 $`\eta`$ 的查詢，$`\mathrm{Sat}_\nu`$ 是指存在值小於 $`\nu`$、以上端 $`\nu`$ 的 $`R^-`$ 滿足要求的見證。由歸納假設，這與以上端 $`\tau`$ 的 $`R^-`$ 滿足要求相同。由假設，這與 $`\mathrm{Sat}_\tau`$ 等價。因此 $`R^-(i,\eta,x,\nu)`$ 與 $`R^-(i,\eta,x,\tau)`$ 的定義一致。$`\mathrm{Good}_\tau(\nu)`$ 也可以把等價性用在要求上，以同樣的方式證明。 $`\square`$

5. **名稱.** 把由以下操作構成之項的值稱為名稱。
   - 最小見證的高度 $`h_\tau(\Phi,f)`$：當 $`\mathrm{Sat}_\tau(\Phi,f)`$ 成立時，可以取得值全都不超過 $`h`$ 的見證（要求為上端 $`\tau`$）的最小 $`h`$。$`\tau`$ 是 $`\kappa`$ 或項的值，$`f`$ 的值是項的值。
   - 下一個好點：大於項的值 $`\gamma`$ 的最小 $`\mathrm{Good}_\tau`$ 點。$`\tau`$ 是 $`\kappa`$ 或項的值。

   項以數編號，項的值由以 $`\mathrm{Top}`$ 為參數的 $`\Pi^2_0`$ 公式決定。最小見證是序數，因此不需選擇即可決定。名稱的順序（項之值的大小）由概括公理成為集合。若 $`f`$ 的值有名稱，則其名稱的有限序列（在模型中有限）可由概括公理與歸納法取得。

   **第一個間隙.** 存在沒有名稱的最小可數序數 $`\nu_0`$。此外，以下兩者之一成立。
   - (a) 名稱全都小於 $`\nu_0`$。
   - (b) 存在大於 $`\nu_0`$ 的最小名稱 $`\nu_1`$，且小於 $`\nu_1`$ 的名稱只有小於 $`\nu_0`$ 者。

   之所以存在沒有名稱的可數序數，是因為若全部都有名稱，則名稱之順序的序型（可數序數）會大於它自身。Goucher 在 z2_eq_bm4 中使用了相同的方法，在不使用選擇公理的情況下構造 BM4 的種子（[FirstGap.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Converse/FirstGap.lean) 的 `firstGap` 與 `nextNamed`）。

6. **鏈.** 小於 $`\nu_0`$ 的序數都有名稱。
   - 情形 (a)：令 $`\tau = \kappa`$, $`\beta = \nu_0`$。$`h_\kappa(\Phi,f)`$ 是名稱，因此小於 $`\nu_0`$。由引理 E，$`\mathrm{Good}_\kappa(\nu_0)`$，且對 $`\delta \lt \nu_0`$ 有 $`\mathrm{Good}_\kappa(\delta) \iff \mathrm{Good}_{\nu_0}(\delta)`$。
   - 情形 (b)：令 $`\tau = \beta = \nu_1`$。$`h = h_{\nu_1}(\Phi,f)`$ 是名稱，且不超過高度 $`\nu_1`$ 之見證的值的最大值，因此小於 $`\nu_1`$。由 (b)，$`h`$ 小於 $`\nu_0`$。由引理 E，$`\mathrm{Good}_{\nu_1}(\nu_0)`$。

   在兩種情形下，$`\gamma \lt \nu_0`$ 的下一個 $`\mathrm{Good}_\tau`$ 點都有名稱，且不超過 $`\nu_0`$，因此小於 $`\nu_0`$，並且是 $`\mathrm{Good}_\beta`$。因此 $`\mathrm{Good}_\beta`$ 的點在 $`\nu_0`$ 之下無界。令 $`c_0`$ 為最小的 $`\mathrm{Good}_\beta`$ 點，$`c_{n+1}`$ 為大於 $`c_n`$ 的最小 $`\mathrm{Good}_\beta`$ 點。這由 $`\beta+1`$ 之 WO 編碼上的 $`R^-`$ 算術地決定，因此 $`c`$ 是集合。

7. **S.** 令 $`\alpha`$ 為 $`\beta+1`$ 之 WO 編碼的定義域，$`\prec`$ 為其順序，$`R`$ 為其上的 $`R^-`$，$`c`$ 為 6 的序列。(S1)–(S3) 由 1 得出。(S4) 由 6 與引理 D 得出。 $`\square`$

**不使用選擇公理.** 1y-wo-por 在第 2 節的第 3 點使用了 $`\omega_1`$ 的正則性（選擇公理）。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ 沒有類的選擇公理，也不證明 $`\omega_1`$ 的正則性。這是因為在 Feferman–Lévy 模型中 $`\omega_1`$ 的共尾數為 $`\omega`$，但其 $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ 滿足所有概括公理。這裡不用閉包點，而用名稱的第一個間隙。名稱以數編號，最小見證不需選擇即可決定，因此既不需要選擇公理，也不需要 $`L`$。

## 6. 結論

**定理（概要）.** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 證明 $`P`$ 的良基性。因此 $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$。

*證明.* 由引理 C' 與引理 A'，在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立。由完備性定理，存在推導。再與第 1 節的外部事實結合。引理 C' 與這個結合已用 Lean 檢驗（`Supplied.lemmaC`、`OneYBounds.upperBound`）。 $`\square`$

**注.**

- 使用 $`\Pi^2_1`$ 概括公理的只有引理 B（第三階的 ATR）。因此預期上界在相當於第三階 $`\mathsf{ATR}_0`$ 的理論（在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入 $`\Pi^2_0`$ 算子之超限遞迴所得者）中也成立。
- $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 不足夠。這是因為它是 $`Z_2`$ 的保守擴張，而 $`|Z_2| \lt |\text{1-Y}|`$。

## 7. $`Z_2`$ 與 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 之間

**$`k`$ 的邊界.** 合併 lower.md 的下界與此上界，得到

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

$`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的序列在 $`k = 0`$ 與 $`k = 1`$ 之間沒有中間的階。因此以下成立。

- 滿足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的 $`k`$ 只有 $`0`$。
- 滿足 $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$ 的最小 $`k`$ 是 $`1`$。
- 不存在使 $`|\Pi^2_k\text{-}\mathsf{CA}_0| = |\text{1-Y}|`$ 的 $`k`$。

**區間的寬度.** $`|Z_2|`$ 與 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ 之間的區間很寬。在低一階的型中，對應的是 $`\Pi^1_0\text{-}\mathsf{CA}_0 = \mathsf{ACA}_0`$ 與 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 之間。

| 理論 | 序數 |
|---|---|
| $`\mathsf{ACA}_0`$ | $`\varepsilon_0`$ |
| $`\mathsf{ACA}_0^+`$（圖靈跳躍的 $`\omega`$ 次反覆） | $`\varphi_2(\varepsilon_0)`$ |
| $`\mathsf{ATR}_0`$ | $`\Gamma_0`$ |
| $`\mathsf{KP}\omega`$, $`\mathsf{ID}_1`$ | $`\psi_0(\varepsilon_{\Omega+1})`$ |
| $`\Pi^1_1\text{-}\mathsf{CA}_0`$ | $`\psi_0(\Omega_\omega)`$ |

在 BMS 中，這個區間相當於全體 2 列矩陣（從 $`(0,0)(1,1)`$ 到 $`(0,0,0)(1,1,1)`$）。在高一階的型中，同樣形式的理論也排列在 $`Z_2`$ 與 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 之間。

- 在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入「存在全體實數的滿足類」所得的理論。它證明 $`\mathrm{Con}(Z_2)`$。
- 第三階的 $`\mathsf{ATR}_0`$（引理 B 的超限遞迴）。

**1-Y 的位置.** 引理 C' 使用引理 B 的地方，只有長度為 $`\omega \cdot \omega_1`$ 的上端謂詞 $`\mathrm{Top}`$ 的遞迴。名稱的論證可以用以 $`\mathrm{Top}`$ 為參數的 $`\Pi^2_0`$ 概括公理進行。因此考慮以下理論。

```math
T_{\mathrm{1Y}} = \Pi^2_0\text{-}\mathsf{CA}_0 + \text{「上端謂詞 } \mathrm{Top} \text{ 存在」}.
```

引理 C' 的證明可以在 $`T_{\mathrm{1Y}}`$ 中進行。由引理 B，$`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash T_{\mathrm{1Y}}`$，因此得到以下上界（概要）。

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

移到低一階的型時，$`\omega_1`$ 對應於 $`\omega`$，$`T_{\mathrm{1Y}}`$ 對應於把圖靈跳躍反覆長度 $`\omega \cdot \omega = \omega^2`$ 的理論。它緊接在 $`\mathsf{ACA}_0^+`$ 之上，且低於 $`\mathsf{ATR}_0`$。由這個對應，預期 1-Y 位於區間 $`(|Z_2|, |\Pi^2_1\text{-}\mathsf{CA}_0|)`$ 中偏下方的位置。這是推測而非證明。

## 8. 未檢驗的事項

| 事項 | 內容 |
|---|---|
| 引理 B 的一般形式 | 取滿足類的形式是概要。第 5 節所使用的形式（不取滿足類的情形）已用 Lean 檢驗（`ClassRec.exists_fix`） |
