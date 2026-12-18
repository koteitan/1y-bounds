[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 數列序數的上下界

1-Y 數列的序數嚴格介於以下兩個理論的證明論序數之間。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|
\lt |\text{1-Y}|
\lt |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

這裡 $`|\text{1-Y}|`$ 表示將 1-Y 規則生成的標準數列按字典序排列所得到的序型。
因此，滿足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的自然數
**只有 $`k=0`$**。由上述不等式和[證明論序數的單調性](lean/OneYBounds/Ordinal3.lean#L79)可排除所有 $`k \ge 1`$ 的情形。

## 主定理

| 結果 | 命題 | 證明 | 首次收錄證明的提交時間（JST） |
|---|---|---|---|
| 1-Y 的下界 | $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert \lt \lvert\text{1-Y}\rvert`$ | [定理 A 的推論和定理 B](lower-zh-hant.md#2-主要結果)（紙本證明） | [2026-12-13 14:08:21](https://github.com/koteitan/1y-bounds/commit/0afbfdbb5ec3c7605b6776daae500e0344c0f46d) |
| 1-Y 的上界 | $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17) | [2026-12-13 23:03:48](https://github.com/koteitan/1y-bounds/commit/09dc27ab862f5fc7d40d207c553cc18901a750f1) |
| 使用兩種遞迴的上界 | $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ | [`Weak.oneY_lt_pto1Y`](lean/OneYBounds/Weak.lean#L377) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 限制層數的上界 | $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert`$ | [`Weak.oneY_le_ptoOmega`](lean/OneYBounds/Weak.lean#L398) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 限制遞迴長度的上界 | $`\lvert\text{1-Y}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ | [`Plus.oneY_le_ptoPlus`](lean/OneYBounds/Plus.lean#L364) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |

表中的時間是首次收錄完整證明的提交時間（日本標準時間）。
這表示證明至遲在該時刻已完成。最後三項證明收錄在同一次提交中。

表中所有上界都已在 [Lean](lean/OneYBounds.lean) 中證明。`Weak` 和 `Plus` 是 `OneYBounds` 中的命名空間。
這些證明尚未確定最後兩項的不等式是否嚴格成立。

### 用於上界的各理論之間的關係

根據在[基礎理論](pi20-ca0-definition-zh-hant.md) $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入的超限遞迴，可以更細緻地比較各個上界。
$`\mathsf{ATR}^3_0`$ 允許三階超限遞迴，$`T_{\mathrm{1Y}}`$ 只允許證明 1-Y 上界時用到的兩種遞迴。
$`T_{\lt\omega}`$ 對其中頂端謂詞的層數設定有限上限，並為每個上限設置一條公理。
$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 將遞迴長度限制在 $`\omega_1`$ 以內。定義見[上界證明第 7 節](upper-zh-hant.md)。

| 序數比較 | Lean 定理（從左到右） |
|---|---|
| $`\lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Weak.ptoOmega_le_pto1Y`](lean/OneYBounds/Weak.lean#L408)、[`Weak.pto1Y_le_ptoATR`](lean/OneYBounds/Weak.lean#L416) |
| $`\lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Plus.ptoOmega_le_ptoPlus`](lean/OneYBounds/Plus.lean#L344)、[`Plus.ptoPlus_le_ptoATR`](lean/OneYBounds/Plus.lean#L353) |
| $`\lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`Weak.ptoATR_le_pto₃`](lean/OneYBounds/Weak.lean#L427) |

### 與其他序數記號的比較

結合以下外部 Lean 證明也能得到 $`|Z_2| \lt |\text{1-Y}|`$。這裡 $`\operatorname{otp}`$ 表示序型。

| 命題 | 外部 Lean 證明 |
|---|---|
| $`\lvert Z_2\rvert = \operatorname{otp}(\mathrm{BM4})`$ | Goucher [`Z2BM4.z2_eq_bm4`](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46) |
| $`\operatorname{otp}(\mathrm{BM4}) \lt \operatorname{otp}(\mathrm{TBMS}) \lt \lvert\text{1-Y}\rvert \lt \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}})`$ | Phyrion1343 [`OrdinalPTO.comparison`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OrdinalPTO.lean#L33) |

Phyrion1343 還證明了 1-Y 的序型等於一個算術理論的證明論序數。
用 $`F_r`$ 表示第 $`r`$ 層以根為下標的反射公理，則 [`oneY_pto`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OneYTruth/ACA.lean#L22) 的第一個等式可以寫成

```math
|\text{1-Y}| = \left|\mathsf{ACA}_0 + \{F_r \mid r \ge 1\}\right|_{\mathrm{WO}}.
```

本儲存庫的 [`wy-pto/`](wy-pto/README-zh-hant.md) 比較了上表中的 weak-magma ω-Y 與官方 ω-Y。

| 結果 | Lean 定理 |
|---|---|
| 官方與 weak-magma 的序型相等。 | [`WyPto.omegaType_eq_weak`](wy-pto/WyPto/Transfer/Cofinality.lean#L46) |
| 存在從 weak-magma 到官方的共尾序嵌入。 | [`WyPto.weakEmbedding_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L35) |
| 兩族種子數列的秩互相共尾。 | [`WyPto.seeds_mutually_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L49) |
| 官方的序型等於在 $`\mathsf{ACA}_0`$ 上加入所有有限鍵長的有限帶反射公理所得理論的 WO-PTO。 | [`WyPto.omegaType_eq_woPTO`](wy-pto/WyPto/Transfer/Cofinality.lean#L64) |

## 1-Y 下界的證明

記標準數列 $`s`$ 的秩為 $`o(s)`$。[使用階梯映射的紙本證明](lower-zh-hant.md#2-主要結果)給出了每個自然數 $`n`$ 對應的下列估計。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,2,4,\ldots,2^{n+2})) \lt o((1,3)),
\qquad |Z_2| \le o((1,3)) \lt |\text{1-Y}|.
```

其中，透過階梯映射的轉移和保守性論證尚未在 Lean 中形式化。關於展開和階梯映射的引理還經過了[有限範圍內的電腦檢驗](#電腦檢驗)。

1. hzyhhzy 用 Lean 證明了 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$（高度不超過 $`n+1`$ 的 BMS 的序型）。Goucher 用 Lean 證明了 BMS 整體的序數等於 $`|Z_2|`$。hzyhhzy 將兩者結合，用 Lean 證明了 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$。
2. 本文定義**階梯映射** $`\mathrm{St}_h`$。它在高度 $`h`$ 的 BMS 矩陣 $`X`$ 之前放置 $`h-1`$ 個行 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$，並對每一行加上 $`(h-1, h-2, \ldots, 0)`$。$`X`$ 的展開 $`X[N]`$ 的像 $`\mathrm{St}_h(X[N])`$ 必定會出現在從 $`\mathrm{St}_h(X)`$ 出發的 BMS 展開路徑上。
3. 該路徑上的矩陣全都在 Phyrion 的編碼 $`D`$ 的像中，對應到 one-layer 的 1-Y 數列。對於 one-layer 數列，1-Y 的展開與 0-Y 的展開一致。Phyrion 用 Lean 證明了 $`D(E^0_N(s)) = D(s)[N]`$。因此 $`\mathrm{seed}(h+1)`$ 之下的 BMS 下降，會轉移為 1-Y 中 $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ 之下的下降。對下降的長度做歸納，得到 $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$。
4. 對 $`\mathcal L_2`$ 的語句而言，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守擴張（以可定義的類擴張模型）。

## 1-Y 上界的證明

[上界證明](upper-zh-hant.md)建構了一棵由 1-Y 山形圖和展開證書組成的數列樹，將這棵樹的 Kleene–Brouwer 序表示為自然數上的序 $`P`$。

```math
|\text{1-Y}| \lt \operatorname{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

1. 將結果非空的展開對應到樹中向子節點的移動，由 [`Child.lt_type`](lean/OneYBounds/Child.lean#L78) 得到左邊的不等式。
2. 由 [`Supplied.lemmaC`](lean/OneYBounds/LemmaC.lean#L478) 和 [`LemmaA.minimumPrinciple_true`](lean/OneYBounds/LemmaA.lean#L33) 可知，$`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型都滿足 $`P`$ 的最小元原理。[`Final.presentation`](lean/OneYBounds/Final.lean#L29) 利用完備性定理得到形式推導，從而證明右邊的不等式。

## 驗證 1-Y 上界的 Lean 證明

1-Y 上界的主定理是 [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17)。根據 `UpperBound` 的[定義](lean/OneYBounds/Statement.lean#L30)，對任意證明 `wo`，只要它證明了生成的 1-Y 數列的字典序是良序，就有 `oneYType wo < pto₃ 1`。我們用以下三種方法進行了驗證。

1. **主定理陳述的審查.** 讓一個與撰寫證明者不同的代理，把陳述中出現的定義一路追溯到 Goucher 的 z2_eq_bm4 與 Mathlib。結果如下。
   - `Presentation₃ k` 是由「只對數做量化的可計算序的公式」與「其最小元原理在 `theory₃ k` 中的推導」所組成的配對。它與 Goucher 的 `Presentation` 逐欄位形式相同。`pto₃ k` 是其序型的上確界，與 Goucher 的 `z2Ordinal` 形式相同。
   - `UpperBound` 並非空真。`wo` 是命題的證明，因此 `oneYType wo` 不依賴於 `wo`，並且存在見證 `Por.generated_strictWellOrder`。
   - 由標準模型中的健全性（`fullModel₃_models`），各呈示的序確實是良基的。因此 `pto₃ 1` 不會大於應有的值。
   - `theory₃ 1` 的公理與 [lower.md](lower-zh-hant.md) 第 1.4 節的定義一致。型 1 的概括公理的本體也允許 $`\Pi^2_1`$，但它可由類的概括公理推出，因此即使把本體限制為 $`\Pi^2_0`$，也是同一個理論（紙本論證）。
   - OneYBounds、1y-wo-por、z2_eq_bm4 中都沒有 `sorry`、`axiom`、`opaque`、`native_decide` 等。`#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`。
   - 1y-wo-por 中 1-Y 的定義與 Phyrion 的 [1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) 一致（差異只有命名空間的重新命名與證明的修正）。
2. **comparator.** 用 [leanprover/comparator](https://github.com/leanprover/comparator)（Lean v4.33.0-rc1 用，附 landrun 沙箱）進行了檢驗。
   - 題目檔案只 import `OneYBounds.Statement`，並以 `sorry` 陳述 `OneYBounds.upperBound : UpperBound` 與 `Por.generated_strictWellOrder`。
   - 證明端是 `OneYBounds.Main`。允許的公理是 `propext`、`Quot.sound`、`Classical.choice`。
   - 結果為「Lean default kernel accepts the solution」。
   - 作為對照，也執行了把陳述改為 `pto₃ 0` 的題目（因陳述不一致而被拒絕），以及不允許 `Classical.choice` 的設定（因違反公理限制而被拒絕）。
3. **expand 的數值比對.** 把 1y-wo-por 的 [`OneY.Numeric.expandValues`](https://github.com/koteitan/1y-wo-por/blob/e3bf087c937ec02171b761cf9cdf4f73e92b4e62/OneY/Expansion.lean#L51) 做成 Lean 的執行檔，與 naruyoko 的 [YNySequence](https://naruyoko.github.io/YNySequence/)（Version 1 (+0.1.1)-a）的 `expand`（以 Node.js 執行 script.js）比較。 **首次比對 549 件，追加比對 4,000 件，共 4,549 件，Lean 與 JS 的輸出全部一致。**
   - **首次比對**以從種子 $`(1,m)`$ 展開得到的標準序列為輸入。先只用 JS 執行以下兩組案例（共 171,000 件，含重複）。
     - 從種子 $`(1,2), \dots, (1,8)`$ 經 9 次以內的展開得到、值不超過 40 且長度不超過 14 的標準序列 1,689 個，與 $`N = 0,1,2,3`$ 的組合 6,756 件
     - 從種子 $`(1,2), \dots, (1,10)`$ 經 40 次以內的展開得到、值不超過 10 且長度不超過 12 的標準序列 27,374 個，與 $`N = 0, \dots, 5`$ 的組合 164,244 件
   - 以 V8 的覆蓋率調查了在這 171,000 件中至少執行過一次的 script.js 程式碼位置。以下 549 件會執行所有這些位置。
     - 值不超過 5 的序列的 540 件
     - 從值不超過 8 的序列中選出的 7 件
     - $`(1,3,6,8,11)`$ 的 $`N = 0`$ 與 $`(1,3,7,15)`$ 的 $`N = 1`$
   - 首次比對的 549 件中，經 `@[csimp]` 最佳化的 Lean 耗時 14 秒，JS 耗時 0.02 秒（Intel Core i7-14700F、WSL2）。
   - **追加比對**的目標是找出會執行到 [`script.js` 第 244 行](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js#L227-L245)的標準序列。首次搜尋時沒有案例執行到這一行。我們從種子 $`(1,3),(1,4),(1,5)`$ 出發，採用廣度優先搜尋，最多展開 32 次。包括中間序列在內，所有序列的長度都不超過 12，各項的值都不超過 64。
     - 依發現順序選出前 1,000 個在 $`N = 1`$ 時會執行到第 244 行的不同標準序列，對每個序列分別取 $`N = 0,1,2,3`$ 比對。用 V8 的覆蓋率工具執行未修改的 `script.js`，統計各分支的件數。
     - 也用 [Yukito 版的 Lean 實作](https://github.com/koteitan/1y-expand-equiv/blob/272302f203389abadd98137c12f0de487075febc/Equiv/Yukito.lean#L578)從種子開始重現所有生成路徑，確認 4,000 件的輸出均與 JS 一致。
   - 在 Lean 這一側，後繼的情形，以及相對於 bad root 的層 $`K`$ 而言 $`k \lt K`$、$`k = K`$、$`k \gt K`$ 這 3 種層的建構方式，全部都有經過。
   - **計算的加速.** `expandValues` 把層與山的列作為不保存值的函數來持有。因此層數（序列的最大值）每增加 1，計算時間約變為 3 倍（$`(1,2,4,8,9)`$ 的 $`N = 0`$ 在 170 秒內無法完成）。
     - 比對時，把 `rows` 與 `layers` 替換成將行 $`0, \dots, c`$ 製成表格來計算的版本 `rowsFast`、`layersFast`。
     - 替換使用了 `@[csimp]`。這是只替換編譯後程式碼的機制，與原定義相等的定理 `rows_eq_rowsFast`、`layers_eq_layersFast` 已用 Lean 證明。定義與證明都沒有改變。
     - 替換只在為此比對而做的工作用副本中進行，沒有放進 1y-wo-por。
     - 首次比對中的 547 件（值不超過 8）也用未經最佳化的版本計算過，兩個版本的輸出逐位元組一致。

### 數值比對的分支與件數

**除了標有 ⛔️ 的 7 個分支以外，表中每個分支都有至少 10 件案例通過比對。** 光是追加比對，就有 145 個不同的標準序列執行了 v 記法分支。

一個標準序列搭配一個展開參數 $`N`$ 算作 1 件。同一案例無論執行同一分支多少次，包括在遞迴呼叫中執行，都只計 1 件。

| script.js 的分支 | 行 | 件數（共 4,549 件） |
|---|---:|---:|
| 後繼（末尾沒有父項） | 181 | 140 |
| 極限（末尾有父項） | 183 | 4,409 |
| 極限 › yamakazi（對角線的末尾為 1） | 193 | 4,409 |
| 極限 › funka（遞迴地展開對角線） | 203 | 580 |
| 極限 › 固定父項之元素的傳遞（v 記法） | 141 | 581 |
| 建立複製（N ≥ 1） | 227 | 3,307 |
| 複製 › 升序 | 257 | 3,307 |
| 升序 › Bb | 260 | 3,005 |
| 升序 › Bb › bad root 的行 | 263 | 3,005 |
| 升序 › Bb › 其他行 | 265 | 3,002 |
| ⛔️ 升序 › Bb › 找不到父項 | 273 | 0 |
| 升序 › Br replace | 281 | 3,307 |
| 升序 › Br replace › funka 時 bad root 的行 | 284 | 435 |
| 升序 › Br replace › 其他行 | 286 | 3,307 |
| 升序 › Br replace › 找不到父項 | 294 | 3,155 |
| 升序 › Br extend | 302 | 435 |
| 升序 › Br extend › funka 時 bad root 的行 | 305 | 435 |
| ⛔️ 升序 › Br extend › 其他行 | 307 | 0 |
| 升序 › Br extend › 找不到父項 | 315 | 435 |
| 升序 › Be | 324 | 3,259 |
| ⛔️ 升序 › Be › funka 時 bad root 的行 | 327 | 0 |
| 升序 › Be › 其他行 | 329 | 3,259 |
| 升序 › Be › 找不到父項 | 337 | 3,259 |
| 複製 › 非升序 | 348 | 3,002 |
| ⛔️ 非升序 › bad root 之行的警告 | 347 | 0 |
| ⛔️ 非升序 › 加上新的階 | 349 | 0 |
| ⛔️ 非升序 › bad root 的行 | 355 | 0 |
| 非升序 › 其他行 | 357 | 3,002 |
| 非升序 › 找不到父項 | 365 | 3,002 |
| 升序判定中 bad root 之階的對應位置為空 | 244 | 3,000 |
| 由山還原為數列 › 值已存在 | 385 | 4,545 |
| 由山還原為數列 › 由左上與父項計算 | 386 | 3,271 |
| ⛔️ 例外「Mountain not complete」 | 388 | 0 |

- funka 在遞迴展開對角線時也會執行 yamakazi，因此 yamakazi 的件數與極限的件數相同。
- Bb、Br replace、Br extend、Be 是 `script.js` 註解中的名稱。

#### 執行到第 244 行的例子

**在 bad root 所在的行與被切除的行之間，可能有些行達不到 bad root 所在的階。** 追加比對的 1,000 個標準序列中，958 個在最外層呼叫中執行到第 244 行，42 個只在展開對角線的遞迴呼叫中執行到該行。$`N = 0`$ 時不建立副本，會跳過這項判定，因此表中計為 3,000 件。

例如，從種子 $`(1,3)`$ 出發，依序使用展開參數 `4,1,1,1,0,1,1,0,1,0,1,0,1,1,1,0`，得到標準序列 $`(1,2,4,8,9,8)`$。行與階都從 0 開始編號，用 `.` 表示空位，山的形狀如下。

```text
行號     0  1  2  3  4  5
第3階    .  .  .  1  .  1
第2階    .  .  1  2  .  2
第1階    .  1  2  4  1  4
第0階    1  2  4  8  9  8
```

bad root 位於第 2 階的第 2 行，切除的是第 5 行。第 2 階只有第 2、3、5 行，因此判定第 4 行時會執行第 244 行的 `isAscending=false`。取 $`N = 1`$ 展開，得到 $`(1,2,4,8,9,7,12,13)`$。

#### 件數為 0 的分支

以下說明標有 ⛔️ 的 7 個分支為何不會執行。這些論證來自對 `script.js` 的分析，未經機器檢驗。

- **Br extend › 其他行（第 307 行）** 進入 Br extend 的只有 bad root 的行，而進入其中 else 的只有 yamakazi 的情形。在 yamakazi 中 `cutHeight` 與 `badRootHeight` 相等，因此 Br extend 的列範圍為空。
- **Be › funka 時 bad root 的行（第 327 行）** 在 funka 中 `badRootHeight` 是 bad root 之行的最上階，因此在 bad root 的行上，Be 的列範圍為空。
- **非升序 › bad root 之行的警告（第 347 行）、非升序 › bad root 的行（第 355 行）** bad root 的階包含 bad root 的行，因此在 bad root 的行上，升序判定在第一步就為真。
- **非升序 › 加上新的階（第 349 行）** 列的編號小於 `seamHeight`，而 `seamHeight` 不超過切割後的階數，因此該階已經存在。
- **Bb › 找不到父項（第 273 行）** 被複製之元素的父項，位於原本的行，或位於同一輪（在 bad root 的行上則為前一輪）所複製的行。該行中已經有同一階的元素。
- **例外「Mountain not complete」（第 388 行）** 在被複製之行的每一階之上，都會建立下一階。各行之複製的最上階是從原本的行的最上階複製而來，因此沒有父項。

#### Lean 的情形區分

在全部 4,409 件極限案例中，最外層呼叫為 yamakazi 時均有 $`K = 0`$，為 funka 時均有 $`K \ge 1`$。

| Lean 的情形區分 | 件數（共 4,549 件） |
|---|---:|
| 後繼（沒有 bad root） | 140 |
| bad root 的層 $`K = 0`$ | 3,829 |
| bad root 的層 $`K \ge 1`$（有 $`k \lt K`$ 的層） | 580 |
| 有 $`k \gt K`$ 的層 | 4,409 |
| bad root 的列 $`d = 0`$ | 954 |
| bad root 的列 $`d \ge 1`$ | 3,455 |

## 電腦檢驗

只用 Node.js 即可執行。不使用外部套件。

```sh
sh tools/run-all.sh                 # 以預設範圍執行全部檢驗
node tools/check-simulation.js 1 3 8 3   # h=1..3，8 行以下，展開引數 3 以下
node tools/check-engine.js PATH/TO/engine.js 6 7 3   # 與 Phyrion 的 y1/engine.js 比對
```

| 腳本 | 檢驗的主張 |
|---|---|
| `tools/check-engine.js` | 本文的 1-Y 實作與 [Phyrion 的 y1/engine.js](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/y1/engine.js) 一致 |
| `tools/check-onelayer.js` | 在 one-layer 數列上 1-Y 的展開 = 0-Y 的展開，且 one-layer 在展開下保持 |
| `tools/check-onelayer-desc.js` | 在 $`(1,2,\ldots,2^m)`$ 的後代上的同一主張 |
| `tools/check-seeds.js` | $`(1,3)[m] = (1,2,\ldots,2^m)`$、$`D(1,2,\ldots,2^m) = R_m`$、$`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$ |
| `tools/check-stair-any.js` | 階梯映射的引理（對任意矩陣） |
| `tools/check-simulation.js` | 對每個生成矩陣 $`X`$，從 $`\mathrm{St}_h(X)`$ 到 $`\mathrm{St}_h(X[N])`$ 的路徑，以及其每一步向 1-Y 的轉移 |

結果在 `results/` 中。全部失敗數為 0。範圍見 [lower.md 第 6 節](lower-zh-hant.md#6-電腦檢驗)。

## 檔案

- [lean/OneYBounds.lean](lean/OneYBounds.lean) 匯入 1-Y 上界的 Lean 證明，並列出各定理相依的公理。
- [lower-zh-hant.md](lower-zh-hant.md) 給出下界的證明和檢驗範圍，[upper-zh-hant.md](upper-zh-hant.md) 解釋上界的證明。
- [wy-pto/README-zh-hant.md](wy-pto/README-zh-hant.md) 給出 ω-Y 的主定理和建置方法。
- [形式化計畫](docs/plan-zh-hant.md)和[進度記錄](docs/task-zh-hant.md)記錄了 1-Y 證明的各個階段。
- `map.html`：從 PrSS 到 WBM 的定義日期與強度的圖。公開版為 [koteitan.github.io/1y-bounds/map.html?lang=zh-hant](https://koteitan.github.io/1y-bounds/map.html?lang=zh-hant)
- `tools/bms.js`：BM4（配合 Goucher 之參考定義的實作）
- `tools/oney.js`：1-Y 數列（Phyrion 之定義的獨立實作）
- `tools/zeroy.js`：0-Y 的編碼 $`D`$ 與解碼 $`F`$
- `tools/staircase.js`：階梯映射 $`\mathrm{St}_h`$ 與 $`R_m`$
- `tools/check-*.js`：檢驗
- `results/`：檢驗的輸出

## 參考文獻

- hzyhhzy, *proof-theoretic-ordinal-results*: <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
- A. P. Goucher, *z2_eq_bm4*: <https://github.com/apgoucher/z2_eq_bm4>
- Phyrion, *1Y-Well-Ordering-Lean*（1-Y 的定義、良序性的 Lean 證明、0-Y 與 BMS 的同構）: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
- Phyrion, 1-Y 之良基性在 ZFC 中的證明: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
- koteitan, *1y-wo-por*（1-Y 之山的定義的解說）: <https://github.com/koteitan/1y-wo-por>
- R. Hunter: <https://arxiv.org/abs/2307.04606>
- MathOverflow 518288: <https://mathoverflow.net/q/518288>
