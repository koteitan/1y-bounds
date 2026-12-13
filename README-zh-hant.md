[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 數列序數的上下界：$`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$

## 問題

關於 1-Y 數列（Y 數列）的序數 $`|\text{1-Y}|`$，以與 [hzyhhzy/proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) 相同的方法（透過 BMS 的列數來度量證明論序數的方法），求出使 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 成立的 $`k`$。
此外，求出使 $`|\text{1-Y}| \lt |\Pi^x_y\text{-}\mathsf{CA}_0|`$ 成立的上界。

## 答案

$`k = 0`$。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o\bigl((1,2,4,\ldots,2^{n+2})\bigr) < o((1,3)),\qquad |\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| .
```

其中 $`o(s)`$ 是 1-Y 標準序列 $`s`$ 的序數，$`|\text{1-Y}|`$ 是全體標準序列在字典序下的序型。

上界為 $`x = 2`$，$`y = 1`$（已用 Lean 檢驗）。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

因此，若此概要正確，則滿足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的只有 $`k = 0`$，而 1-Y 的序數介於 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 與 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的證明論序數之間。這個區間很寬（在低一階的型中相當於 $`\mathsf{ACA}_0`$ 與 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 之間，在 BMS 中相當於全體 2 列矩陣）。詳見 [upper.md](upper-zh-hant.md) 第 7 節。
若使用者原本想寫的是 $`\Pi^1_k`$，則對所有 $`k`$ 都有 $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$。

上界在兩個更弱的理論中也成立（已用 Lean 檢驗；見 [upper-zh-hant.md](upper-zh-hant.md) 第 7 節）：

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

這裡 $`\mathsf{ATR}^3_0`$ 是第三階 $`\mathsf{ATR}_0`$（在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入沿著對類良基的關係之 $`\Pi^2_0`$ 算子的超限遞迴），$`T_{\mathrm{1Y}}`$ 是在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上只加入上界證明所用的兩個遞迴的理論。

用數詞限制上端謂詞的層，得到滿足 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$ 的理論 $`T_{\lt\omega}`$（已用 Lean 檢驗）。第一個 $`\le`$ 是否為嚴格不等號尚不清楚。$`T_{\lt\omega}`$ 包含於理論 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 中，後者只在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入長度至多為 $`\omega_1`$ 的遞迴，是 $`\mathsf{ACA}_0^+`$ 在第三階中的類似物。因此 $`|\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$（已用 Lean 檢驗）。

## 方法

1. hzyhhzy 用 Lean 證明了 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$（高度不超過 $`n+1`$ 的 BMS 的序型）。Goucher 用 Lean 證明了 BMS 整體的序數等於 $`|Z_2|`$。hzyhhzy 將兩者結合，用 Lean 證明了 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$。
2. 本文定義**階梯映射** $`\mathrm{St}_h`$。它在高度 $`h`$ 的 BMS 矩陣 $`X`$ 之前放置 $`h-1`$ 個行 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$，並對每一行加上 $`(h-1, h-2, \ldots, 0)`$。$`X`$ 的展開 $`X[N]`$ 必定會出現在從 $`\mathrm{St}_h(X)`$ 出發的 BMS 展開路徑上。
3. 該路徑上的矩陣全都在 Phyrion 的編碼 $`D`$ 的像中，對應到 one-layer 的 1-Y 數列。對於 one-layer 數列，1-Y 的展開與 0-Y 的展開一致。Phyrion 用 Lean 證明了 $`D(E^0_N(s)) = D(s)[N]`$。因此 $`\mathrm{seed}(h+1)`$ 之下的 BMS 下降，會轉移為 1-Y 中 $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ 之下的下降。對下降的長度做歸納，得到 $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$。
4. 對 $`\mathcal L_2`$ 的語句而言，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守擴張（以可定義的類擴張模型）。

上界依照以下步驟。

1. Phyrion 在 ZFC 中證明了 1-Y 的良基性（紙本證明）。用到強度的只有一個步驟：由 $`L_{\omega_1}`$ 上的真理謂詞塔及其上的 Skolem 閉包，構造可數序數的序列 $`\alpha_0 \lt \alpha_1 \lt \cdots`$。後半部只讀取該序列的編碼。
2. 本文取表示此序列存在的 $`\Sigma^1_2`$ 語句 $`\mathsf S`$，並以概要說明 $`\mathsf{ATR}_0 + \mathsf S`$ 證明 1-Y 的良基性。
3. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 證明第三階的 ATR（類上的超限遞迴），並利用由此構造的上端謂詞，以及名稱（項的值）的第一個間隙，在不使用選擇公理的情況下證明 $`\mathsf S`$。

下界的詳細定義與證明見 [lower.md](lower-zh-hant.md)，上界的概要見 [upper.md](upper-zh-hant.md)。$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定義見 [pi20-ca0-definition.md](pi20-ca0-definition-zh-hant.md)。

## 哪些已證明

| 部分 | 狀態 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$、$`\sup = \lvert Z_2\rvert`$ | hzyhhzy 與 Goucher 的 Lean 證明 |
| 1-Y 的良序性、正準重構、$`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion 的 Lean 證明 |
| one-layer 引理、階梯映射的引理、種子等式、組裝、$`\Pi^2_0`$ 的保守性 | 本文的紙本證明 + 電腦檢驗（未以 Lean 形式化） |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本文的概要（upper.md）。已用 Lean 檢驗 |
| $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本文的概要（upper.md 第 7 節）。已用 Lean 檢驗 |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert`$ | 本文的概要（upper.md 第 7 節）。已用 Lean 檢驗 |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | 本文的概要（upper.md 第 7 節）。已用 Lean 檢驗 |

## 上界 Lean 證明的驗證

Lean 的主定理是 `OneYBounds.upperBound : UpperBound`（[lean/OneYBounds/Main.lean](lean/OneYBounds/Main.lean)）。`UpperBound` 是這樣一個命題：「對於所生成之 1-Y 數列的字典序之良序性的任何證明 `wo`，都有 `oneYType wo < pto₃ 1`」（[lean/OneYBounds/Statement.lean](lean/OneYBounds/Statement.lean)）。以下列 3 種方法確認了這一點。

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
3. **expand 的數值比對.** 把 1y-wo-por 的 `OneY.Numeric.expandValues` 做成 Lean 的執行檔，與 naruyoko 的 [YNySequence](https://naruyoko.github.io/YNySequence/)（Version 1 (+0.1.1)-a）的 `expand`（以 Node.js 執行 script.js）比較。
   - 輸入取為從種子 $`(1,m)`$ 經展開得到的標準序列。首先只用 JS 執行以下 2 組（共 171,000 件，含重複）。
     - 從種子 $`(1,2), \dots, (1,8)`$ 經 9 次以內的展開得到、值不超過 40 且長度不超過 14 的標準序列 1,689 個，與 $`N = 0,1,2,3`$ 的組合 6,756 件
     - 從種子 $`(1,2), \dots, (1,10)`$ 經 40 次以內的展開得到、值不超過 10 且長度不超過 12 的標準序列 27,374 個，與 $`N = 0, \dots, 5`$ 的組合 164,244 件
   - 以 V8 的覆蓋率調查了在這 171,000 件中至少執行過一次的 script.js 程式碼位置。以下 549 件會執行所有這些位置。
     - 值不超過 5 的序列的 540 件
     - 從值不超過 8 的序列中選出的 7 件
     - $`(1,3,6,8,11)`$ 的 $`N = 0`$ 與 $`(1,3,7,15)`$ 的 $`N = 1`$
   - 結果：549 件全部 Lean 與 JS 的輸出一致。
   - 執行時間（Intel Core i7-14700F、WSL2）：549 件中，以 csimp 替換後的 Lean 為 14 秒，JS 為 0.02 秒。
   - `expand` 的分支中，有 8 個在 171,000 件中都沒有被執行。其中 7 個可以從程式碼看出對任何輸入都不會被執行（理由寫在下表之後）。
   - 在 Lean 這一側，後繼的情形，以及相對於 bad root 的層 $`K`$ 而言 $`k \lt K`$、$`k = K`$、$`k \gt K`$ 這 3 種層的建構方式，全部都有經過。
   - **計算的加速.** `expandValues` 把層與山的列作為不保存值的函數來持有。因此層數（序列的最大值）每增加 1，計算時間約變為 3 倍（$`(1,2,4,8,9)`$ 的 $`N = 0`$ 在 170 秒內無法完成）。
     - 比對時，把 `rows` 與 `layers` 替換成將行 $`0, \dots, c`$ 製成表格來計算的版本 `rowsFast`、`layersFast`。
     - 替換使用了 `@[csimp]`。這是只替換編譯後程式碼的機制，與原定義相等的定理 `rows_eq_rowsFast`、`layers_eq_layersFast` 已用 Lean 證明。定義與證明都沒有改變。
     - 替換只在為此比對而做的工作用副本中進行，沒有放進 1y-wo-por。
     - 替換後版本的輸出，與以未替換版本計算的 547 件（值不超過 8）逐位元組相同。

### 數值比對的分支與件數

對 script.js 的 `expand` 的每個分支，計算執行了該分支內敘述的案例數。

| script.js 的分支 | 行 | 比對的 549 件 |
|---|---:|---:|
| 後繼（末尾沒有父項） | 181 | 140 |
| 極限（末尾有父項） | 183 | 409 |
| 極限 › yamakazi（對角線的末尾為 1） | 193 | 409 |
| 極限 › funka（遞迴地展開對角線） | 203 | 16 |
| 極限 › 固定父項之元素的傳遞（v 記法） | 141 | 1 |
| 建立複製（N ≥ 1） | 227 | 307 |
| 複製 › 升序 | 257 | 307 |
| 升序 › Bb | 260 | 5 |
| 升序 › Bb › bad root 的行 | 263 | 5 |
| 升序 › Bb › 其他行 | 265 | 2 |
| ⛔️ 升序 › Bb › 找不到父項 | 273 | 0 |
| 升序 › Br replace | 281 | 307 |
| 升序 › Br replace › funka 時 bad root 的行 | 284 | 12 |
| 升序 › Br replace › 其他行 | 286 | 307 |
| 升序 › Br replace › 找不到父項 | 294 | 158 |
| 升序 › Br extend | 302 | 12 |
| 升序 › Br extend › funka 時 bad root 的行 | 305 | 12 |
| ⛔️ 升序 › Br extend › 其他行 | 307 | 0 |
| 升序 › Br extend › 找不到父項 | 315 | 12 |
| 升序 › Be | 324 | 259 |
| ⛔️ 升序 › Be › funka 時 bad root 的行 | 327 | 0 |
| 升序 › Be › 其他行 | 329 | 259 |
| 升序 › Be › 找不到父項 | 337 | 259 |
| 複製 › 非升序 | 348 | 2 |
| ⛔️ 非升序 › bad root 之行的警告 | 347 | 0 |
| ⛔️ 非升序 › 加上新的階 | 349 | 0 |
| ⛔️ 非升序 › bad root 的行 | 355 | 0 |
| 非升序 › 其他行 | 357 | 2 |
| 非升序 › 找不到父項 | 365 | 2 |
| 升序判定中 bad root 之階的對應位置為空 | 244 | 0 |
| 由山還原為數列 › 值已存在 | 385 | 545 |
| 由山還原為數列 › 由左上與父項計算 | 386 | 271 |
| ⛔️ 例外「Mountain not complete」 | 388 | 0 |

- 件數是至少執行過一次該分支內敘述的案例數。在遞迴呼叫中執行的情形也計入。以 V8 的覆蓋率量測。
- funka 的案例在遞迴地展開對角線的過程中也會執行 yamakazi。因此 yamakazi 的件數與極限的件數相同。在最外層的呼叫中成為 yamakazi 的，在 549 件中有 393 件。
- Bb、Br replace、Br extend、Be 是 script.js 註解中的名稱。
- 件數為 0 的 8 個分支，在 171,000 件中都沒有被執行。其中標上 ⛔️ 的 7 個，基於以下理由對任何輸入都不會被執行。這是閱讀 script.js 所做的論證，沒有經過機器檢驗。
  - Br extend › 其他行（第 307 行）：進入 Br extend 的只有 bad root 的行，而進入其中 else 的只有 yamakazi 的情形。在 yamakazi 中 `cutHeight` 與 `badRootHeight` 相等，因此 Br extend 的列範圍為空。
  - Be › funka 時 bad root 的行（第 327 行）：在 funka 中 `badRootHeight` 是 bad root 之行的最上階，因此在 bad root 的行上，Be 的列範圍為空。
  - 非升序 › bad root 之行的警告（第 347 行）、非升序 › bad root 的行（第 355 行）：bad root 的階包含 bad root 的行，因此在 bad root 的行上，升序判定在第一步就為真。
  - 非升序 › 加上新的階（第 349 行）：列的編號小於 `seamHeight`，而 `seamHeight` 不超過切割後的階數，因此該階已經存在。
  - Bb › 找不到父項（第 273 行）：被複製之元素的父項，位於原本的行，或位於同一輪（在 bad root 的行上則為前一輪）所複製的行。該行中已經有同一階的元素。
  - 例外「Mountain not complete」（第 388 行）：在被複製之行的每一階之上，都會建立下一階。各行之複製的最上階是從原本的行的最上階複製而來，因此沒有父項。
- 剩下的「升序判定中 bad root 之階的對應位置為空」（第 244 行），取決於山的這樣一個性質：位於 bad root 的行與被切割的行之間的行，是否必定存在於 bad root 的階中。這無法僅由程式碼決定，尚未確認。

Lean 這一側的情形區分與件數如下。在極限的全部 409 件中，最外層的呼叫成為 yamakazi 的案例，與 Lean 中 bad root 的層為 $`K = 0`$ 的案例一致（funka 對應於 $`K \ge 1`$）。

| Lean 的情形區分 | 比對的 549 件 |
|---|---:|
| 後繼（沒有 bad root） | 140 |
| bad root 的層 $`K = 0`$ | 393 |
| bad root 的層 $`K \ge 1`$（有 $`k \lt K`$ 的層） | 16 |
| 有 $`k \gt K`$ 的層 | 409 |
| bad root 的列 $`d = 0`$ | 402 |
| bad root 的列 $`d \ge 1`$ | 7 |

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

- `lower.md`：下界的定義、定理、證明、檢驗範圍
- `upper.md`：上界證明的概要
- `docs/plan.md`：以 Lean 形式化上界的計畫
- `docs/task.md`：進度樹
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
