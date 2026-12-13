[← Back](../README-zh-hant.md) | [Chinese (Simplified)](plan-zh-hans.md) | [Chinese (Traditional)](plan-zh-hant.md) | [English](plan.md) | [Japanese](plan-ja.md) | [Korean](plan-ko.md)

# upper.md 形式化的計畫

**狀態.** M0（語言、理論、序數的定義與目標定理的陳述）、M1（外部的 (E1)–(E4) 與內部語言）、M2（引理 A'）、M3（WO 編碼上的 $`R`$ 與 (S1)–(S3)）、M4（不依賴編碼、引理 D、引理 E）、M5（三階的內部語言、引理 B、上端謂詞 $`\mathrm{Top}`$）、M6（名稱、第一個間隙、鏈、引理 C'）已完成。M7（結合）也已完成。引理 C' 已證明（`Supplied.lemmaC`），目標定理 `UpperBound` 已在沒有任何假設的情況下證明（`OneYBounds.upperBound`）。進度見 [task.md](task-zh-hant.md)。Lean 程式碼在 [lean/](../lean/) 中。以下其餘部分是計畫。這裡寫下以 Lean 證明 [upper.md](../upper-zh-hant.md) 之上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ 的計畫。證明論序數使用與 Goucher 和 hzyhhzy 相同的定義。

## 0. 摘要

- 目標是證明第 1 節的命題 `UpperBound`。$`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ 是把 Goucher 對 $`|Z_2|`$ 的定義擴展到三階語言而定義的。
- 證明與 Goucher 相同，經由完備性定理。證明在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中，某個遞迴的序 $`P`$ 的最小元原理成立。$`P`$ 的序型取為至少 $`|\text{1-Y}|+1`$。
- 把 upper.md 舊版的概要，在三處改組為容易形式化的形式。upper.md 已改寫為改組後的形式。

| 部分 | 舊版的 upper.md | 本計畫 |
|---|---|---|
| 語意層 | $`L_{\omega_1}`$ 上的真理塔、Skolem 閉包、Mostowski 坍縮 | 序數上的關係 $`R`$（[1y-wo-por](https://github.com/koteitan/1y-wo-por) 基於 patterns of resemblance 的語意層） |
| 引理 A | 在模型內部重新證明組合層 | 證書（Goucher 的方法）。在模型內部只證明檢查器的健全性 |
| 供給語句 | 序列 $`(\alpha_n)`$ 與塔的編碼 | 只陳述標籤結構 $`(\alpha, \prec, R, c)`$ 之存在的語句 |

- 規模估計為 6 萬至 12 萬行（第 3 節）。作為比較，Goucher 的 z2_eq_bm4 為 46,027 行。

## 1. 目標定理

Goucher 的邏輯函式庫（[z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)）是多種類的一階邏輯。強完備性定理以接受簽名之符號編碼（`SymbolCoding`）的一般形式證明（[NativeCompleteness.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/NativeCompleteness.lean)）。在二階算術的簽名 `sig`（種類為數與集合）旁邊，加入三階的簽名。

| 名稱 | 內容 |
|---|---|
| `sig₃` | 種類有數、集合、類 3 種。函數為 $`0, S, +, \cdot`$。關係為「數 $`\in`$ 集合」與「集合 $`\in`$ 類」2 種 |
| `theory₃ k` | [lower.md 第 1.4 節](../lower-zh-hant.md#14-理論與證明論序數) 的 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的公理 |
| `Presentation₃ k` | Goucher 的 `Presentation` 的欄位（算術比較公式、遞迴性、遞移性、可比較性），以及在 `theory₃ k` 中最小元原理的 Hilbert 推導 |
| `pto₃ k` | 遍及全體 `Presentation₃ k` 的序型上確界。這就是 $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ |
| `oneYType wo` | 所生成的 1-Y 數列全體 `GeneratedExpr` 在字典序 `GeneratedLt` 下的序型。定義為 1y-wo-por 的 [OneY/Dynamics.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/Dynamics.lean)（Phyrion 的定義） |

`Presentation₃` 與 hzyhhzy 的 `FragmentPresentation`（[Fragment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Fragment.lean)）形式相同。但不具有 $`Z_2`$ 之推導的欄位。比較公式以 `sig` 書寫，再以 `Reduct.formula` 翻譯為 `sig₃`（第 2.3 節）。最小元原理的語句，對「數 $`\in`$ 集合」的關係使用 z2_eq_bm4 的 `minimumSentence`。

```lean
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1
```

`wo` 由 1y-wo-por 的 `generated_strictWellOrder expansion_wellFounded` 給出。這與 Goucher 的 `bm4Type wo` 形式相同。

Lean 的檔案如下（共 12,000 行）。都不含 `sorry`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。

| 檔案 | 內容 |
|---|---|
| [Theory3.lean](../lean/OneYBounds/Theory3.lean) | `sig₃`、$`\Pi^2_k`$ 公式 `Pi2`、`theory₃ k`、在標準模型 `fullModel₃` 中公理成立（`fullModel₃_models`）、完備性定理的應用 `derive₃` |
| [Ordinal3.lean](../lean/OneYBounds/Ordinal3.lean) | `Presentation₃ k`、由健全性得到的良基性、`pto₃ k`、`pto₃` 的單調性 |
| [Statement.lean](../lean/OneYBounds/Statement.lean) | `oneYType`、`UpperBound`、最後一步的引理 `oneYType_lt_pto₃_of_lt_type` |
| [Rank.lean](../lean/OneYBounds/Rank.lean) | (E2) `Gen.exists_le_expand`、序型的比較 `oneYType_lt_type` |
| [Free.lean](../lean/OneYBounds/Free.lean) | 自由框架（`Term`、`Fact`、`Derives`）、其有限反射 `finiteReflection`、自由框架中的 (E1) `step` |
| [Cert.lean](../lean/OneYBounds/Cert.lean) | 證書的行 `Line`、檢查器 `Valid` 與 `Accept`、自由框架的推導可以寫成證書 `certified`、每一步都有被接受的證書 `exists_accept` |
| [Reduct.lean](../lean/OneYBounds/Reduct.lean) | 從 `sig` 到 `sig₃` 的翻譯 `formula` 與真假的一致 `satisfies_formula`、去除類的結構 `reduct`、它是 Goucher 之 `Z2` 的模型 `reduct_models`、最小元原理語句的轉移 `trueIn_minimumPrinciple` |
| [Arith.lean](../lean/OneYBounds/Arith.lean) | 以 de Bruijn 編號書寫變數的內部語言（`Tm`、`Fm`）、語意 `Fm.holds`、到 `sig` 之公式的轉換與讀取 `Fm.read`、$`Z_2`$ 模型中的概括、歸納法、最小數原理 |
| [ModelArith.lean](../lean/OneYBounds/ModelArith.lean) | $`Z_2`$ 模型中加法與順序的性質、配對與 β 函數之值的上界 |
| [Code.lean](../lean/OneYBounds/Code.lean) | 圖式、項、事實、行、證書到數的編碼，標準模型 `Std` |
| [Form.lean](../lean/OneYBounds/Form.lean) | 配對的分解與序列讀取的公式（量詞全部有界），以及在任何模型中都成立的語意引理 |
| [Check.lean](../lean/OneYBounds/Check.lean) | 檢查器的公式 `accept`，及其語意 `Accept`（`holds_accept`） |
| [CheckStd.lean](../lean/OneYBounds/CheckStd.lean) | 被接受之證書的編碼在標準模型中滿足檢查器的公式 `accept_code` |
| [Tree.lean](../lean/OneYBounds/Tree.lean) | 樹 $`T`$ 之節點的公式 `node`、Kleene–Brouwer 序 `kb`、序 $`P`$ 的公式 `ord`，及其語意 |
| [TreeStd.lean](../lean/OneYBounds/TreeStd.lean) | 在標準模型中 $`P`$ 是嚴格線性序（`ord_irrefl`、`ord_trans`、`ord_total`）、子節點的存在 `exists_child` |
| [ArithFree.lean](../lean/OneYBounds/ArithFree.lean) | 把不含集合變數的公式寫成算術公式 `Fm.writeA`、具有兩個自由變數的形式 `Fm.twoF` |
| [Decide.lean](../lean/OneYBounds/Decide.lean) | 有界公式的評估 `Fm.evalL` 是原始遞迴的，且與標準模型中的真假一致 |
| [Order.lean](../lean/OneYBounds/Order.lean) | $`P`$ 的比較公式 `formula` 是算術的（`arithmetic`）、遞迴的（`recursive`），且是線性序（`transitive`、`comparable`） |
| [Child.lean](../lean/OneYBounds/Child.lean) | 節點與序列的對應 `SeqNode`、根之下的種子節點 `start`、子節點 `child`、比較公式為 `formula` 之呈示的序型大於 $`|\text{1-Y}|`$ `lt_type` |
| [Supply.lean](../lean/OneYBounds/Supply.lean) | 供給語句的集合 `Data`（標籤、$`\prec`$、$`R`$、鏈）與 (S1)–(S4) `Holds` |
| [SoundForm.lean](../lean/OneYBounds/SoundForm.lean) | 健全性之歸納法的不變條件 `qF`、以概括構造之集合的公式，及其語意 |
| [Sound.lean](../lean/OneYBounds/Sound.lean) | 檢查器的健全性 `sound`：被接受的證書把表示移到末尾標籤較小的表示 |
| [MinForm.lean](../lean/OneYBounds/MinForm.lean) | 表示 `repF`、最左路徑的節點 `pathF`、末尾標籤之集合 `yF` 的公式，及其語意 |
| [Minimum.lean](../lean/OneYBounds/Minimum.lean) | 最小元的論證：最左路徑的子節點 `path_child`、$`Y`$ 非空 `y_nonempty`、$`Y`$ 向下延伸 `y_step`、最小元的存在 `minimum` |
| [LemmaA.lean](../lean/OneYBounds/LemmaA.lean) | 引理 A'：在 $`Z_2`$ 的模型 `minimumSentence_true` 與 `theory₃ k` 之模型的縮減 `minimumPrinciple_true` 中 $`P`$ 的最小元原理 |
| [Final.lean](../lean/OneYBounds/Final.lean) | 引理 C' 的主張 `LemmaC`、以它為假設的 $`P`$ 的呈示 `presentation`、以引理 C' 與展開的良基性為假設的目標定理 `upperBound` |
| [Recursion.lean](../lean/OneYBounds/Recursion.lean) | 以內部語言之公式給出的局部算子沿著良基編碼的超限遞迴 `recursion`（使用 z2_eq_bm4 的 `DiagramRecursion.history`） |
| [Keys.lean](../lean/OneYBounds/Keys.lean) | $`R`$ 之遞迴的鍵 $`(k, \eta, a, b)`$、$`(b, k, \eta)`$ 之字典序的編碼 `keyCode`、其良基性 `minimum` |
| [Resemble.lean](../lean/OneYBounds/Resemble.lean) | 查詢的滿足 `Sat`、遞迴的一步 `Rule`（第 2.4 節的 $`R^-`$）、它只讀取低於鍵的部分 `keyRule_local` |
| [Construct.lean](../lean/OneYBounds/Construct.lean) | 每個 WO 編碼的供給語句之集合 `exists_data`，以及它滿足 (S1)–(S3) `holds_of_data` |
| [Good.lean](../lean/OneYBounds/Good.lean) | 好點 `Good`、引理 D `chain_rule`、由好點的遞增序列得到供給語句成立 `holds_of_good`、引理 E `replace`、可數上端的情形 `good_top` |
| [Transport.lean](../lean/OneYBounds/Transport.lean) | 沿著初始段的同構 `PIso`，查詢的滿足與參數可以轉移（`sat_along`、`params_along`）、$`R^-`$ 透過同構互相轉移 `transport` |
| [Arith3.lean](../lean/OneYBounds/Arith3.lean) | 三階的內部語言（`Fm3`，具有類的量詞與「集合 $`\in`$ 類」）、語意 `Fm3.holds`、到 `sig₃` 的轉換與讀取、由 $`\Pi^2_1`$ 概括公理得到的集合與類的概括（`setOf`、`classOf`） |
| [ClassRec.lean](../lean/OneYBounds/ClassRec.lean) | 引理 B：沿著類上之良基序、以類為參數的 $`\Pi^2_0`$ 算子的遞迴 `exists_fix` |
| [CodeForm.lean](../lean/OneYBounds/CodeForm.lean) | 關於 WO 編碼的公式（良序 `woF`、初始段的同構 `initIsoF`、`Below`、遞迴的不動點 `fixF`），以及以集合表示組 $`(l, V, a, b)`$ 的編碼 `Enc` |
| [Top.lean](../lean/OneYBounds/Top.lean) | 上端謂詞：類上端的滿足 `SatK`、階段的公式 `StageTop`、階段之順序 `LtTop` 的遞移性與良基性、階段只讀取前面的階段 `stage_local`、$`\mathrm{Top}`$ 的存在 `exists_top` |
| [TopIso.lean](../lean/OneYBounds/TopIso.lean) | $`\mathrm{Top}`$ 不依賴編碼：初始段同構的編碼同時屬於 $`\mathrm{Top}`$ `mem_of_topR` |
| [Val.lean](../lean/OneYBounds/Val.lean) | 項的值：4 種項（見證的高度 $`h_\kappa`$ 與 $`h_s`$，下一個好點 $`\mathrm{next}_\kappa`$ 與 $`\mathrm{next}_s`$）之階段的公式 `StageVal`、由引理 B 得到的值的類 `exists_val`、值在初始段同構的意義下唯一 `val_unique` |
| [Names.lean](../lean/OneYBounds/Names.lean) | 名稱 `Raw`、沒有名稱的最小型 $`\nu_0`$ 與情形 (a)、(b) `gap`、各操作之值的存在（`val_winK`、`val_winS`、`val_goodK`、`val_goodS`） |
| [Assemble.lean](../lean/OneYBounds/Assemble.lean) | 沿著見證之初始段同構的轉移 `transfer`、$`R^-`$ 之編碼的替換（`fix_agree`、`sat_fix`）、好點的遞增序列 `chain` |
| [LemmaC.lean](../lean/OneYBounds/LemmaC.lean) | 引理 C' `lemmaC`：情形 (a) `caseA`（引理 E）、情形 (b) `caseB`（`good_top`）。只以展開的良基性為假設的目標定理 `upperBound` |
| [Main.lean](../lean/OneYBounds/Main.lean) | 使用 1y-wo-por 之 `Por.expansion_wellFounded` 的、沒有假設的目標定理 `upperBound`，及其序型的形式 `generated_lt_pto₃` |
| [Weak.lean](../lean/OneYBounds/Weak.lean) | 遞迴公理 `recSentence`，理論 `theoryATR`（$`\mathsf{ATR}^3_0`$）、`theory1Y`（$`T_{\mathrm{1Y}}`$）、`theoryOmega`（$`T_{\lt\omega}`$），它們的序數 `ptoIn`，以及不等式 `oneY_lt_pto1Y`、`pto1Y_le_ptoATR`、`ptoATR_le_pto₃`、`oneY_le_ptoOmega`、`ptoOmega_le_pto1Y` |
| [Layer.lean](../lean/OneYBounds/Layer.lean) | 層以 $`L`$ 為界的序 $`P_L`$（`ordLFm`）及其表示，關於 $`P_L`$ 的引理 A' `minimumPrincipleL_true`，種子的秩小於 $`\mathrm{otp}(P_{L(m)})`$ `typein_seed_lt_type` |
| [Plus.lean](../lean/OneYBounds/Plus.lean) | 塊序 $`\lhd^c_{\omega_1}`$ `LtBlock`，用長度為 $`\omega_1`$ 的遞迴構造 $`\mathrm{Top}`$ 的一層 `step`，直到層 $`L`$ 的 $`\mathrm{Top}`$ `exists_topL`，理論 `theoryPlus`（$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$）以及不等式 `ptoOmega_le_ptoPlus`、`ptoPlus_le_ptoATR`、`oneY_le_ptoPlus` |

## 2. 證明的形式

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

### 2.1 序 P

令 $`T`$ 為以下有限序列 $`\sigma`$ 全體所成的樹。

```math
\sigma = \bigl(D_0, (D_1, c_1), \ldots, (D_j, c_j)\bigr)
```

其中 $`D_i`$ 是非空的圖式（1y-wo-por 的 `Diagram`），$`c_i`$ 是作為步 $`(D_{i-1}, D_i)`$ 的證書而被檢查器 `Cert.Accept` 接受者（第 2.3 節）。在編碼為數時，序列的項取為配對 $`(D_i, c_i)`$（其中 $`c_0 = 0`$），序列的編碼取為「長度與 β 函數之編碼」的配對中最小者（`Tree.node`）。1-Y 的展開不出現在樹的定義中。$`P`$ 是把 $`T`$ 的 Kleene–Brouwer 序轉移到整個 $`\mathbb N`$ 上所得的序。非 $`T`$ 之編碼的數全部放在 $`T`$ 的編碼之下，它們之間依數的大小排列。根（空序列）是最大元。

節點 $`\sigma \in T`$ 承載序列 $`s`$，是指 $`\sigma`$ 的最後圖式是 $`s`$ 的圖式 `exprDiagram s`。空序列由所有非 $`T`$ 之編碼的數承載。

在外部（Lean 的型別論）證明以下各點。

- (E1) 對非空序列 $`s`$ 與 $`N`$，若 $`s[N]`$ 非空，則步 $`(\texttt{exprDiagram}\ s, \texttt{exprDiagram}\ s[N])`$ 有被接受的證書（`Cert.exists_accept`，已證明）。不需要「出發的序列是所生成的序列」這一假設。因此，對承載 $`s`$ 的節點，存在承載 $`s[N]`$ 的子節點，或非 $`T`$ 之編碼的數。
- (E2) 在 $`G`$ 中若 $`t \lt_{\mathrm{lex}} s`$，則對某個 $`N`$ 有 $`t \le_{\mathrm{lex}} s[N]`$。這由 1y-wo-por 的 `generated_exprLt_iff`（在 $`G`$ 上 $`\lt_{\mathrm{lex}}`$ 與經由展開的可達性一致）得出。因此 $`T`$ 之根的秩至少為 $`|\text{1-Y}|`$。已用 Lean 證明（`Gen.exists_le_expand`）。
- (E3) 在 $`P`$ 中子節點小於父節點，非 $`T`$ 之編碼的數小於任何節點。每個節點之下都有對應各展開之子節點的良序，其序型大於 $`|\text{1-Y}|`$（`oneYType_lt_type`，已證明）。因此 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$（`Child.lt_type`，已證明）。不需要樹的秩與 Kleene–Brouwer 序之序型的一般性比較。
- (E4) $`P`$ 以算術公式表示，是遞迴的，且是 $`\mathbb N`$ 上的線性序（`Order.arithmetic`、`Order.recursive`、`Order.transitive`、`Order.comparable`，已證明）。公式的量詞全部有界，因此標準模型中的真假由原始遞迴的評估函數決定（`Decide.Fm.holds_std`）。

### 2.2 供給語句 S

$`\mathsf S`$ 是以下主張。

> 存在集合 $`\alpha \subseteq \mathbb N`$、關係 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、序列 $`c : \mathbb N \to \alpha`$，滿足以下條件。
>
> - (S1) $`\prec`$ 是 $`\alpha`$ 的良序。
> - (S2) 若 $`R(k,\eta,a,b)`$，則 $`a \prec b`$。若 $`\eta' \prec \eta`$ 且 $`R(k,\eta,p,q)`$，則 $`R(k,\eta',p,q)`$。
> - (S3) 有限反射 `FiniteReflection` 對模型中的所有有限圖式成立。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$，且對所有 $`k`$ 與 $`r \le p \lt q`$ 有 $`R(k, c_r, c_p, c_q)`$。

(S1) 是 $`\Pi^1_1`$，其餘是算術的，因此 $`\mathsf S`$ 是 $`\Sigma^1_2`$ 語句。在 Lean 中不把 $`\mathsf S`$ 寫成語句，而是以 $`Z_2`$ 模型的 4 個集合 `Supply.Data` 及其滿足的條件 `Supply.Holds` 來陳述。(S1) 是遞移性，以及與 $`\alpha`$ 相交的集合有 $`\prec`$ 的極小元（良基性）。(S3) 陳述：對模型中的圖式（長度可以是非標準的）與標籤函數（集合），由 1y-wo-por 之 `FiniteReflection` 的假設，可得見證函數（`Supply.Reflection`）。(S1)–(S4) 是把組合層之入口定理所要求的 6 個假設（1y-wo-por 的 [notes/01-design.md](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) 第 2.3 節），針對可數結構陳述而成。在 ZFC 中，把 1y-wo-por 的 $`R`$ 與鏈 $`c`$ 限制到小於 $`\rho = \sup_t c_t`$ 的部分所得者滿足 $`\mathsf S`$。

### 2.3 引理 A'（證書）：在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立

**語言.** 引理 A' 以二階語言 `sig` 陳述。從 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型去除類所得的結構是 Goucher 之 `Z2` 的模型（`Reduct.reduct_models`，已證明）。因此可以 import 並使用 Goucher 之 z2_eq_bm4 的內部工具。檢查器與序的公式，以具有數變數與集合變數的小型語言書寫。原子公式使用 z2_eq_bm4 的配對、大小關係、Gödel 的 β 函數（`DiagramColumns`、`DiagramFormula`），並具備到 `sig` 之公式的轉換，以及在任意模型中讀取的引理（1-3-2-1）。$`\mathsf S`$ 不寫成語句。引理 C' 證明：從 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型去除類所得的結構中，存在滿足 `Supply.Holds` 的集合。

**證書.** 單步引理 `expand_lastRepresentation_lower`（1y-wo-por 的 [OneY/RootIndexed/ExpansionWellFounded.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/RootIndexed/ExpansionWellFounded.lean)）對標籤的型 $`\alpha`$ 是一般的。使用的假設只有遞移性、$`R \Rightarrow \prec`$、弱化、有限反射 4 個，不使用良基性。證書的規則為以下 5 個。

1. 遞移性
2. 由 $`R(k,\eta,a,b)`$ 得 $`a \prec b`$
3. 弱化
4. 有限反射的一次應用（引入新的標籤符號）
5. 假設（出發之圖式的邊）

以此規則生成的符號結構（自由框架）滿足 4 個假設。對它應用單步引理，則對每個標準的 $`s`$ 與 $`N`$，可得到 $`s[N]`$ 之圖式的表示，以及末尾標籤變小的推導。把該推導寫出來的就是證書。Goucher 把 BM4 的展開定理應用於自由框架來製作證書。這是相同的方法。

證書是行的序列（`Cert.Line`）。每一行陳述自由框架的 1 個事實，其前提從前面各行的事實中尋找，不以行號指定。因此，把 2 個被接受的序列接起來的序列也被接受，自由框架的所有推導都能寫成證書（`Cert.certified`）。步的證書（`Cert.Step`）由行的序列，以及作為新圖式之標籤的項的序列組成。檢查器 `Cert.Accept` 檢查：行的序列是否被接受，以及其事實中是否包含「項的序列表示新圖式，且末尾標籤小於出發圖式的末尾生成元」。在編碼為數時，以配對表示項，以 β 函數表示序列。

**內部.** 在 $`Z_2 + \mathsf S`$ 的模型 $`M`$ 中證明以下各點。

1. 檢查器的健全性（1-3-4-3-1）。若有 $`D`$ 的表示 $`g`$，以及步 $`(D, D')`$ 的被接受證書，則存在 $`D'`$ 的表示 $`g'`$，其末尾標籤按 $`\prec`$ 小於 $`g`$ 的末尾標籤。證明是對行做歸納。把從項的編碼到標籤的函數作為集合持有，當有限反射的行中出現新的項時，用 (S3) 選取見證來擴充。證書的長度可以是非標準的（`Sound.sound`，已證明）。
2. 最小元（1-3-4-3-2）。假設集合 $`X`$ 非空，且沒有 $`P`$ 的最小元。$`X`$ 不含非 $`T`$ 之編碼的數（若含有，則其中最小的數就是 $`P`$ 的最小元）。令 $`L`$ 為「子樹與 $`X`$ 相交，且其左邊沒有 $`X`$ 之元素」的節點的集合。根屬於 $`L`$。$`L`$ 的節點有屬於 $`L`$ 的子節點（若沒有，該節點就是 $`X`$ 的最小元）。令 $`Y`$ 為 $`L`$ 中非根節點之最後圖式的表示的末尾標籤全體。根之子節點的圖式可以用 (S4) 的鏈表示，因此 $`Y`$ 非空。由 1，$`Y`$ 的每個元素都有按 $`\prec`$ 比它小的 $`Y`$ 的元素。這與 (S1) 矛盾（`Minimum.minimum`，已證明）。寫成最小元原理之語句形式的是 `LemmaA.minimumSentence_true`，轉移到 `theory₃ k` 之模型的是 `LemmaA.minimumPrinciple_true`。

既不需要構造無限路徑，也不需要關於 Kleene–Brouwer 序的一般定理。$`Y`$ 的定義含有對表示之集合的量化，但 $`Z_2`$ 的概括公理對所有公式都成立。

不需要在模型內部重新證明 1-Y 的組合層（約 29,000 行）。在模型內部使用的只有圖式與證書的編碼。

### 2.4 引理 C'：在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中 $`\mathsf S`$ 成立

證明的概要見 [upper.md 第 5 節](../upper-zh-hant.md#5-引理-c)。這裡把它分割為形式化的單位。

1. **R（已完成）.** Lean 的 $`R`$ 是 1y-wo-por 之 $`R`$ 的向下的一半 $`R^-`$。層 $`k`$ 的查詢是圖式、切點、對上端之要求三者的組（`Supply.DiagOK`）。查詢在高度 $`\gamma`$ 成立（`Resemble.Sat`），是指存在值小於 $`\gamma`$ 的遞增函數，以 $`R^-`$ 滿足原子，並以上端 $`\gamma`$ 的 $`R^-`$ 滿足要求。$`R^-(k,\theta,a,b)`$ 是指 $`\theta \le a \lt b`$，且對所有「參數小於 $`a`$、層 $`k`$ 之具名根小於 $`\theta`$」的查詢，若在高度 $`b`$ 成立，則在高度 $`a`$ 也成立（`Resemble.Rule`）。1y-wo-por 的 $`R`$ 要求 $`\Sigma_1`$ 真理在兩個方向上一致，但 (S2)–(S4) 使用的只有從 $`b`$ 到 $`a`$ 的方向。在 WO 編碼 $`W`$ 上，把鍵 $`(k,\theta,a,b)`$ 按 $`(b,k,\theta)`$ 的字典序排列（`Keys`），以 z2_eq_bm4 的 `DiagramRecursion.history` 遞迴（`Arith.recursion`）。每個階段都是算術的，因此可以在 $`Z_2`$ 的模型中進行，既不需要 $`\mathsf{ATR}_0`$ 的一般理論，也不需要可數結構的滿足關係。(S1)–(S3) 已對所有 $`Z_2`$ 模型的所有 WO 編碼證明（`Construct.exists_data`、`Construct.holds_of_data`）。
2. **不依賴編碼.** 初始段同構的兩個 WO 編碼上的 $`R^-`$，可透過同構互相轉移。由此可以把 $`R^-`$ 當作可數序數（z2_eq_bm4 的 `OrdinalTypes`）上的關係處理。
3. **引理 D（鏈）.** 令上端 $`T`$ 的好點為 $`\mathrm{Good}_T(\delta) :\iff \forall k\ R^-(k,\delta,\delta,T)`$。若 $`\delta \lt \delta' \lt T`$ 都是好點，則對所有 $`k`$ 與 $`\theta \le \delta`$ 有 $`R^-(k,\theta,\delta,\delta')`$。因此好點的遞增序列是 (S4) 的鏈。這是二階的論證。
4. **引理 E（上端的替換）.** 令 $`a \lt \tau`$，並假設：若參數小於 $`a`$ 的查詢在高度 $`\tau`$ 成立，則可以取得值小於 $`a`$ 的見證。此時對 $`\theta \le x \lt a`$ 有 $`R^-(k,\theta,x,a) \iff R^-(k,\theta,x,\tau)`$，且 $`a`$ 是上端 $`\tau`$ 的好點。對 $`(k,\theta)`$ 做歸納。$`\tau`$ 為可數序數的情形，與下面第 5 點之 $`\kappa`$ 的情形，以一個抽象的引理處理。
5. **上端謂詞.** 令 $`\kappa`$ 為全體可數序數（$`\omega_1`$，類），以對 $`(k,\theta) \in \omega \times \kappa`$ 的遞迴構造 $`\mathrm{Top}_k(\theta,x) :\iff R^-(k,\theta,x,\kappa)`$。每個階段都是以類為參數的 $`\Pi^2_0`$ 算子。使用引理 B（第三階的超限遞迴）。使用 $`\Pi^2_1`$ 概括公理的只有這裡。
6. **名稱（已完成）.** 以最小見證的高度 $`h_\kappa`$ 與 $`h_s`$（上端為 $`\kappa`$ 或項 $`s`$ 的值）、下一個好點 $`\mathrm{next}_\kappa`$ 與 $`\mathrm{next}_s`$ 這 4 種操作構造項（`Val`）。$`h`$ 是「使見證的值全都不超過 $`x`$ 的最小 $`x`$」。把項的值稱為名稱。名稱的順序由以 $`\mathrm{Top}`$ 為參數的 $`\Pi^2_0`$ 概括公理成為集合。由 Goucher 之 z2_eq_bm4 的 `FirstGap.firstGap` 與 `FirstGap.nextNamed`（曾用於在不使用選擇公理的情況下構造 BM4 的種子），存在沒有名稱的最小可數序數 $`a`$，且名稱全都小於 $`a`$，或者在 $`a`$ 之上存在最小的名稱 $`b`$，而小於 $`b`$ 的名稱只有小於 $`a`$ 者。
7. **鏈（已完成）.** 名稱全都小於 $`a`$ 的情形，令 $`\tau = \kappa`$, $`T = a`$；存在 $`b`$ 的情形，令 $`\tau = T = b`$。最小見證的高度有名稱，因此引理 E 的假設成立。小於 $`a`$ 之 $`\gamma`$ 的下一個好點也有名稱，且不超過 $`a`$，因此小於 $`a`$。因此 $`\mathrm{Good}_T`$ 在 $`a`$ 之下無界。取其最初的 $`\omega`$ 個作為 $`c`$，使用引理 D。$`\alpha`$ 與 $`\prec`$ 取自 $`T+1`$ 的 WO 編碼。

### 2.5 結合

令 $`M`$ 為 `theory₃ 1` 的模型。

1. 從 $`M`$ 去除類所得的結構 $`M_2`$ 是 $`Z_2`$ 的模型（`Reduct.reduct_models`）。
2. 由第 2.4 節，$`M_2`$ 中存在滿足 `Supply.Holds` 的集合。
3. 由第 2.3 節，$`\mathrm{WO}(P)`$ 在 $`M_2`$ 中成立。
4. 最小元原理是「有元素的集合有極小元」這一主張，而集合在 $`M`$ 與 $`M_2`$ 中相同，因此翻譯後的 $`P`$ 的最小元原理在 $`M`$ 中成立（`Reduct.trueIn_minimumPrinciple`）。3 與 4 已由 `LemmaA.minimumPrinciple_true` 證明。
5. 由完備性定理（`derive₃`）得到在 `theory₃ 1` 中的推導，從而得到 `Presentation₃ 1` 的元素。
6. 由 (E3)，其序型大於 $`|\text{1-Y}|`$。由 `oneYType_lt_pto₃_of_lt_type` 得到目標命題。

1–6 已以「以引理 C'（`Final.LemmaC`）與展開的良基性（`WellFounded Step`）為假設」的形式證明（`Final.upperBound`）。由於引理 C' 已證明（`Supplied.lemmaC`），目標定理已以只假設展開之良基性的形式證明（`Supplied.upperBound`）。展開的良基性由 1y-wo-por 的 `Por.expansion_wellFounded` 給出，因此目標定理已在沒有任何假設的情況下證明（`OneYBounds.upperBound`）。

## 3. 階段

| 階段 | 內容 | 估計（行） | 可用資產 |
|---|---|---|---|
| M0（已完成） | `sig₃`、`theory₃`、`Presentation₃`、`pto₃`、在標準模型 $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ 中的健全性、完備性定理的應用、目標命題的陳述 | 464（實際） | Goucher 的邏輯函式庫 |
| M1（已完成） | 外部：自由框架與證書的存在 (E1)、(E2)、(E3)、$`P`$ 的算術化與遞迴性 (E4)、內部語言 | 3,571（實際） | 1y-wo-por 的組合層、Goucher 與 hzyhhzy 的算術化工具 |
| M2（已完成） | 引理 A' 的內部：縮減到二階語言、檢查器的健全性、最小元的論證 | 1,742（實際） | Goucher 對檢查器之健全性的證明（相同形式） |
| M3（已完成） | WO 編碼上 $`R^-`$ 的超限遞迴與 (S1)–(S3)（第 2.4 節第 1 點） | 797（實際） | z2_eq_bm4 的 `DiagramRecursion` |
| M4（已完成） | 不依賴編碼、引理 D、引理 E（第 2.4 節第 2–4 點） | 689（實際） | z2_eq_bm4 的 `OrdinalChart`、`OrdinalTypes` |
| M5（已完成） | 三階的內部語言、引理 B、上端謂詞（第 2.4 節第 5 點） | 1,624（實際） | `Reduct` 的翻譯、M3 之遞迴的形式 |
| M6（已完成） | $`\mathrm{Top}`$ 不依賴編碼、名稱、第一個間隙、鏈、引理 C'（第 2.4 節第 6、7 點） | 1,960（實際） | z2_eq_bm4 的 `FirstGap`、`OrdinalTypes` |
| M7（已完成） | 結合與目標定理 | 65（實際） | 1y-wo-por 的 `Por.expansion_wellFounded` |

已完成的部分為 11,000 行。先前的計畫中有在模型內部構造 $`L`$ 的階段（15,000–30,000 行），但由於第 2.4 節之名稱的方法而不再需要。

## 4. 依賴與授權

- z2_eq_bm4 與 hzyhhzy 的 proof-theoretic-ordinal-results 沒有授權聲明。與 hzyhhzy 相同，只作為 lake 的依賴取得固定的版本，不複製程式碼。
- 1y-wo-por（Apache-2.0，含有對 Phyrion 之程式碼的修改）也作為 lake 的依賴。複製或修改程式碼時，在 THIRDPARTY.md 中寫明出處與著作權聲明。
- 工具鏈配合 z2_eq_bm4 使用 Lean v4.33.0-rc1。1y-wo-por 是針對 v4.33.1 與 Mathlib v4.33.1，但 ZeroY/、OneY/、Por/BMS/ 只 import Lean 的核心，Por/ 的其餘部分只 import Mathlib 的 3 個模組（`Mathlib.Algebra.Order.BigOperators.Group.List`、`Mathlib.Data.List.GetD`、`Mathlib.SetTheory.Cardinal.Regular`），因此以 v4.33.0-rc1 與 z2_eq_bm4 的 Mathlib（`eba3d88`）可以直接建置（已確認）。依賴的版本在 [lakefile.toml](../lean/lakefile.toml) 中固定（z2_eq_bm4 為 `fd800ec`，1y-wo-por 為 `bc30234`）。

## 5. 未確定事項

| 事項 | 內容 |
|---|---|
| `pto₃` 非平凡 | 由標準模型中的健全性，`pto₃ k` 不小於任何呈示的序型，但尚未構造呈示的例子（例如 $`\omega`$）。可以用 M2 與 M3 的工具構造 |

## 6. 後續工作

M0–M7 已完成，上界的形式化已結束。剩下的是第 5 節的事項。

Goucher 之 z2_eq_bm4 的 Converse/（約 12,000 行）針對 BM4 形式化了相同形式的論證（自由生成的框架、有限的證書、模型中檢查器的健全性）。由於沒有授權聲明，不複製程式碼，而是使用可以 import 的部分（例如 `Source/Constructible/` 中原始遞迴關係的算術化）。

建置是在 `lean/` 中執行 `leanman build`（或 `lake build`）。z2_eq_bm4 之 Mathlib 快取的取得方式見 z2_eq_bm4 的 README。
