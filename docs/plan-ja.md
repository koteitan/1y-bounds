[← Back](../README-ja.md) | [Chinese (Simplified)](plan-zh-hans.md) | [Chinese (Traditional)](plan-zh-hant.md) | [English](plan.md) | [Japanese](plan-ja.md) | [Korean](plan-ko.md)

# upper.md の形式化の計画

**状態.** M0 (言語・理論・順序数の定義と目標の定理の記述)、M1 (外側の (E1)–(E4) と内部の言語)、M2 (補題 A')、M3 (WO 符号の上の $`R`$ と (S1)–(S3))、M4 (符号に依らないこと、補題 D、補題 E)、M5 (三階の内部の言語、補題 B、上端の述語 $`\mathrm{Top}`$)、M6 (名前、最初の隙間、鎖、補題 C') が済んだ。M7 (結合) も済んだ。補題 C' は証明済みであり (`Supplied.lemmaC`)、目標の定理 `UpperBound` は仮定なしに証明済みである (`OneYBounds.upperBound`)。進捗は [task.md](task-ja.md) にある。Lean のコードは [lean/](../lean/) にある。残りは計画である。[upper.md](../upper-ja.md) の上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ を Lean で証明する計画を書く。証明論的順序数は Goucher と hzyhhzy と同じ定義を使う。

## 0. 要約

- 目標は 1 節の命題 `UpperBound` を証明することである。$`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ は、Goucher の $`|Z_2|`$ の定義を三階の言語に広げて定める。
- 証明は Goucher と同じく完全性定理を通す。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで、ある再帰的な順序 $`P`$ の最小元原理が成り立つことを示す。$`P`$ の順序型は $`|\text{1-Y}|+1`$ 以上にとる。
- upper.md の旧版の概略を、形式化しやすい形に三か所組み替えた。upper.md は組み替えた形に書き直してある。

| 部分 | 旧版の upper.md | この計画 |
|---|---|---|
| 意味の層 | $`L_{\omega_1}`$ 上の真理の塔、Skolem 閉包、Mostowski 崩壊 | 順序数の上の関係 $`R`$ ([1y-wo-por](https://github.com/koteitan/1y-wo-por) の patterns of resemblance による意味の層) |
| 補題 A | 組合せの層をモデルの内部で証明し直す | 証書 (Goucher の方法)。モデルの内部では検査器の健全性だけを示す |
| 供給文 | 列 $`(\alpha_n)`$ と塔の符号 | ラベルの構造 $`(\alpha, \prec, R, c)`$ の存在だけを述べる文 |

- 規模の見積りは 6〜12 万行である (3 節)。比較として、Goucher の z2_eq_bm4 は 46,027 行である。

## 1. 目標の定理

Goucher の論理ライブラリ ([z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)) は多ソートの一階論理である。強完全性定理は、署名の記号の符号化 (`SymbolCoding`) を受け取る一般的な形で証明されている ([NativeCompleteness.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/NativeCompleteness.lean))。二階算術の署名 `sig` (ソートは数と集合) の横に、三階の署名を足す。

| 名前 | 内容 |
|---|---|
| `sig₃` | ソートは数・集合・クラスの 3 つ。関数は $`0, S, +, \cdot`$。関係は「数 $`\in`$ 集合」と「集合 $`\in`$ クラス」の 2 つ |
| `theory₃ k` | [lower.md の 1.4 節](../lower-ja.md#14-理論と証明論的順序数) の $`\Pi^2_k\text{-}\mathsf{CA}_0`$ の公理 |
| `Presentation₃ k` | Goucher の `Presentation` の欄 (算術的な比較論理式、再帰性、推移性、比較可能性) と、`theory₃ k` での最小元原理の Hilbert 導出 |
| `pto₃ k` | `Presentation₃ k` 全体にわたる順序型の上限。これが $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ である |
| `oneYType wo` | 生成された 1-Y 数列全体 `GeneratedExpr` の辞書式順序 `GeneratedLt` の順序型。定義は 1y-wo-por の [OneY/Dynamics.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/Dynamics.lean) (Phyrion の定義) |

`Presentation₃` は hzyhhzy の `FragmentPresentation` ([Fragment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Fragment.lean)) と同じ形である。ただし $`Z_2`$ の導出の欄は持たない。比較論理式は `sig` で書き、`Reduct.formula` で `sig₃` に翻訳する (2.3 節)。最小元原理の文は z2_eq_bm4 の `minimumSentence` を「数 $`\in`$ 集合」の関係について使う。

```lean
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1
```

`wo` は 1y-wo-por の `generated_strictWellOrder expansion_wellFounded` で与えられる。これは Goucher の `bm4Type wo` と同じ形である。

Lean のファイルは次のとおりである (計 12,000 行)。どれも `sorry` を含まず、公理は `propext`、`Classical.choice`、`Quot.sound` だけである。

| ファイル | 内容 |
|---|---|
| [Theory3.lean](../lean/OneYBounds/Theory3.lean) | `sig₃`、$`\Pi^2_k`$ 論理式 `Pi2`、`theory₃ k`、標準モデル `fullModel₃` で公理が成り立つこと (`fullModel₃_models`)、完全性定理の適用 `derive₃` |
| [Ordinal3.lean](../lean/OneYBounds/Ordinal3.lean) | `Presentation₃ k`、健全性による整礎性、`pto₃ k`、`pto₃` の単調性 |
| [Statement.lean](../lean/OneYBounds/Statement.lean) | `oneYType`、`UpperBound`、最後の段の補題 `oneYType_lt_pto₃_of_lt_type` |
| [Rank.lean](../lean/OneYBounds/Rank.lean) | (E2) `Gen.exists_le_expand`、順序型の比較 `oneYType_lt_type` |
| [Free.lean](../lean/OneYBounds/Free.lean) | 自由な枠 (`Term`、`Fact`、`Derives`)、その有限反映 `finiteReflection`、自由な枠での (E1) `step` |
| [Cert.lean](../lean/OneYBounds/Cert.lean) | 証書の行 `Line`、検査器 `Valid` と `Accept`、自由な枠の導出が証書に書けること `certified`、どの段にも受理される証書があること `exists_accept` |
| [Reduct.lean](../lean/OneYBounds/Reduct.lean) | `sig` から `sig₃` への翻訳 `formula` と真偽の一致 `satisfies_formula`、クラスを除いた構造 `reduct`、それが Goucher の `Z2` のモデルであること `reduct_models`、最小元原理の文の移送 `trueIn_minimumPrinciple` |
| [Arith.lean](../lean/OneYBounds/Arith.lean) | 変数を de Bruijn 番号で書く内部の言語 (`Tm`、`Fm`)、意味 `Fm.holds`、`sig` の論理式への変換と読み取り `Fm.read`、$`Z_2`$ のモデルでの内包・帰納法・最小数原理 |
| [ModelArith.lean](../lean/OneYBounds/ModelArith.lean) | $`Z_2`$ のモデルでの加法と順序の性質、対と β 関数の値の上界 |
| [Code.lean](../lean/OneYBounds/Code.lean) | 図式・項・事実・行・証書の数への符号化、標準モデル `Std` |
| [Form.lean](../lean/OneYBounds/Form.lean) | 対の分解と列の読み取りの論理式 (量化子はすべて有界) と、どのモデルでも成り立つ意味の補題 |
| [Check.lean](../lean/OneYBounds/Check.lean) | 検査器の論理式 `accept` と、その意味 `Accept` (`holds_accept`) |
| [CheckStd.lean](../lean/OneYBounds/CheckStd.lean) | 受理される証書の符号が標準モデルで検査器の論理式を満たすこと `accept_code` |
| [Tree.lean](../lean/OneYBounds/Tree.lean) | 木 $`T`$ の節点の論理式 `node`、Kleene–Brouwer 順序 `kb`、順序 $`P`$ の論理式 `ord` と、その意味 |
| [TreeStd.lean](../lean/OneYBounds/TreeStd.lean) | 標準モデルで $`P`$ が狭義線形順序であること (`ord_irrefl`、`ord_trans`、`ord_total`)、子の節点の存在 `exists_child` |
| [ArithFree.lean](../lean/OneYBounds/ArithFree.lean) | 集合変数のない論理式を算術的な論理式として書くこと `Fm.writeA`、二つの自由変数を持つ形 `Fm.twoF` |
| [Decide.lean](../lean/OneYBounds/Decide.lean) | 有界な論理式の評価 `Fm.evalL` が原始再帰的であり、標準モデルでの真偽と一致すること |
| [Order.lean](../lean/OneYBounds/Order.lean) | $`P`$ の比較論理式 `formula` が算術的で (`arithmetic`)、再帰的で (`recursive`)、線形順序であること (`transitive`、`comparable`) |
| [Child.lean](../lean/OneYBounds/Child.lean) | 節点と列の対応 `SeqNode`、根の下の種の節点 `start`、子の節点 `child`、比較論理式が `formula` である表示の順序型が $`|\text{1-Y}|`$ より大きいこと `lt_type` |
| [Supply.lean](../lean/OneYBounds/Supply.lean) | 供給文の集合 `Data` (ラベル、$`\prec`$、$`R`$、鎖) と、(S1)–(S4) `Holds` |
| [SoundForm.lean](../lean/OneYBounds/SoundForm.lean) | 健全性の帰納法の不変条件 `qF` と、内包で作る集合の論理式、その意味 |
| [Sound.lean](../lean/OneYBounds/Sound.lean) | 検査器の健全性 `sound`: 受理された証書は表現を末尾のラベルが小さい表現に移す |
| [MinForm.lean](../lean/OneYBounds/MinForm.lean) | 表現 `repF`、左端の道の節点 `pathF`、末尾のラベルの集合 `yF` の論理式と、その意味 |
| [Minimum.lean](../lean/OneYBounds/Minimum.lean) | 最小元の議論: 左端の道の子 `path_child`、$`Y`$ が空でないこと `y_nonempty`、$`Y`$ が下に伸びること `y_step`、最小元の存在 `minimum` |
| [LemmaA.lean](../lean/OneYBounds/LemmaA.lean) | 補題 A': $`Z_2`$ のモデル `minimumSentence_true` と、`theory₃ k` のモデルの縮約 `minimumPrinciple_true` での $`P`$ の最小元原理 |
| [Final.lean](../lean/OneYBounds/Final.lean) | 補題 C' の主張 `LemmaC`、それを仮定とした $`P`$ の表示 `presentation`、補題 C' と展開の整礎性を仮定とした目標の定理 `upperBound` |
| [Recursion.lean](../lean/OneYBounds/Recursion.lean) | 内部の言語の論理式で与えた局所的な作用素の、整礎な符号に沿った超限再帰 `recursion` (z2_eq_bm4 の `DiagramRecursion.history` を使う) |
| [Keys.lean](../lean/OneYBounds/Keys.lean) | $`R`$ の再帰の鍵 $`(k, \eta, a, b)`$ と、$`(b, k, \eta)`$ の辞書式順序の符号 `keyCode`、その整礎性 `minimum` |
| [Resemble.lean](../lean/OneYBounds/Resemble.lean) | 質問の充足 `Sat`、再帰の一段 `Rule` (2.4 節の $`R^-`$)、それが鍵より下しか読まないこと `keyRule_local` |
| [Construct.lean](../lean/OneYBounds/Construct.lean) | WO 符号ごとの供給文の集合 `exists_data` と、それが (S1)–(S3) を満たすこと `holds_of_data` |
| [Good.lean](../lean/OneYBounds/Good.lean) | 良い点 `Good`、補題 D `chain_rule`、良い点の増加列から供給文が成り立つこと `holds_of_good`、補題 E `replace`、可算な上端の場合 `good_top` |
| [Transport.lean](../lean/OneYBounds/Transport.lean) | 始切片の同型 `PIso` に沿って質問の充足とパラメータが移ること (`sat_along`、`params_along`)、$`R^-`$ が同型で移り合うこと `transport` |
| [Arith3.lean](../lean/OneYBounds/Arith3.lean) | 三階の内部の言語 (`Fm3`、クラスの量化子と「集合 $`\in`$ クラス」を持つ)、意味 `Fm3.holds`、`sig₃` への変換と読み取り、$`\Pi^2_1`$ 内包公理による集合とクラスの内包 (`setOf`、`classOf`) |
| [ClassRec.lean](../lean/OneYBounds/ClassRec.lean) | 補題 B: クラスの上の整礎な順序に沿った、クラスをパラメータとする $`\Pi^2_0`$ の作用素の再帰 `exists_fix` |
| [CodeForm.lean](../lean/OneYBounds/CodeForm.lean) | WO 符号についての論理式 (整列順序 `woF`、始切片の同型 `initIsoF`、`Below`、再帰の不動点 `fixF`) と、組 $`(l, V, a, b)`$ を集合で表す符号 `Enc` |
| [Top.lean](../lean/OneYBounds/Top.lean) | 上端の述語: クラスの上端での充足 `SatK`、段の論理式 `StageTop`、段の順序 `LtTop` の推移性と整礎性、段が前の段しか読まないこと `stage_local`、$`\mathrm{Top}`$ の存在 `exists_top` |
| [TopIso.lean](../lean/OneYBounds/TopIso.lean) | $`\mathrm{Top}`$ が符号に依らないこと: 始切片が同型な符号は同時に $`\mathrm{Top}`$ に属する `mem_of_topR` |
| [Val.lean](../lean/OneYBounds/Val.lean) | 項の値: 4 種の項 (証人の高さ $`h_\kappa`$ と $`h_s`$、次の良い点 $`\mathrm{next}_\kappa`$ と $`\mathrm{next}_s`$) の段の論理式 `StageVal`、補題 B による値のクラス `exists_val`、値が始切片の同型を除いて一意であること `val_unique` |
| [Names.lean](../lean/OneYBounds/Names.lean) | 名前 `Raw`、名前のない最小の型 $`\nu_0`$ と場合 (a)、(b) `gap`、各操作の値の存在 (`val_winK`、`val_winS`、`val_goodK`、`val_goodS`) |
| [Assemble.lean](../lean/OneYBounds/Assemble.lean) | 証人の始切片の同型に沿った移送 `transfer`、$`R^-`$ の符号の取り替え (`fix_agree`、`sat_fix`)、良い点の増加列 `chain` |
| [LemmaC.lean](../lean/OneYBounds/LemmaC.lean) | 補題 C' `lemmaC`: 場合 (a) `caseA` (補題 E)、場合 (b) `caseB` (`good_top`)。展開の整礎性だけを仮定とした目標の定理 `upperBound` |
| [Main.lean](../lean/OneYBounds/Main.lean) | 1y-wo-por の `Por.expansion_wellFounded` を使った、仮定のない目標の定理 `upperBound` と、その順序型の形 `generated_lt_pto₃` |
| [Weak.lean](../lean/OneYBounds/Weak.lean) | 再帰公理 `recSentence`、理論 `theoryATR` ($`\mathsf{ATR}^3_0`$)、`theory1Y` ($`T_{\mathrm{1Y}}`$)、`theoryOmega` ($`T_{\lt\omega}`$)、その順序数 `ptoIn`、不等式 `oneY_lt_pto1Y`、`pto1Y_le_ptoATR`、`ptoATR_le_pto₃`、`oneY_le_ptoOmega`、`ptoOmega_le_pto1Y` |
| [Layer.lean](../lean/OneYBounds/Layer.lean) | 層を $`L`$ で制限した順序 $`P_L`$ (`ordLFm`) とその提示、$`P_L`$ についての補題 A' `minimumPrincipleL_true`、種の順位が $`\mathrm{otp}(P_{L(m)})`$ より小さいこと `typein_seed_lt_type` |
| [Plus.lean](../lean/OneYBounds/Plus.lean) | ブロック順序 $`\lhd^c_{\omega_1}`$ `LtBlock`、長さ $`\omega_1`$ の再帰による $`\mathrm{Top}`$ の 1 層 `step`、層 $`L`$ までの $`\mathrm{Top}`$ `exists_topL`、理論 `theoryPlus` ($`\Pi^2_0\text{-}\mathsf{CA}_0^+`$)、不等式 `ptoOmega_le_ptoPlus`、`ptoPlus_le_ptoATR`、`oneY_le_ptoPlus` |

## 2. 証明の形

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

### 2.1 順序 P

$`T`$ を次の有限列 $`\sigma`$ 全体の木とする。

```math
\sigma = \bigl(D_0, (D_1, c_1), \ldots, (D_j, c_j)\bigr)
```

ここで $`D_i`$ は空でない図式 (1y-wo-por の `Diagram`) であり、$`c_i`$ は段 $`(D_{i-1}, D_i)`$ の証書として検査器 `Cert.Accept` に受理されるものである (2.3 節)。数への符号化では、列の項を対 $`(D_i, c_i)`$ (ただし $`c_0 = 0`$) とし、列の符号は長さと β 関数の符号の対のうち最小のものとする (`Tree.node`)。1-Y の展開は木の定義に現れない。$`P`$ は、$`T`$ の Kleene–Brouwer 順序を $`\mathbb N`$ 全体に移したものである。$`T`$ の符号でない数はすべて $`T`$ の符号より下に置き、それらの間は数の大小で並べる。根 (空列) が最大元になる。

節点 $`\sigma \in T`$ が列 $`s`$ を担うとは、$`\sigma`$ の最後の図式が $`s`$ の図式 `exprDiagram s` であることとする。空の列は、$`T`$ の符号でない数がすべて担う。

外側 (Lean の型理論) で次を示す。

- (E1) 空でない列 $`s`$ と $`N`$ について $`s[N]`$ が空でなければ、段 $`(\texttt{exprDiagram}\ s, \texttt{exprDiagram}\ s[N])`$ に受理される証書がある (`Cert.exists_accept`、証明済み)。出発点の列が生成された列であるという仮定は要らない。よって、$`s`$ を担う節点には、$`s[N]`$ を担う子の節点か、$`T`$ の符号でない数がある。
- (E2) $`G`$ で $`t \lt_{\mathrm{lex}} s`$ なら、ある $`N`$ で $`t \le_{\mathrm{lex}} s[N]`$ である。これは 1y-wo-por の `generated_exprLt_iff` ($`G`$ の上で $`\lt_{\mathrm{lex}}`$ と展開による到達が一致する) から従う。よって $`T`$ の根の階数は $`|\text{1-Y}|`$ 以上である。 Lean で証明済みである (`Gen.exists_le_expand`)。
- (E3) $`P`$ では子の節点が親の節点より小さく、$`T`$ の符号でない数はどの節点よりも小さい。どの節点の下にも展開ごとの子の節点がある整列順序の順序型は $`|\text{1-Y}|`$ より大きい (`oneYType_lt_type`、証明済み)。よって $`\mathrm{otp}(P) \gt |\text{1-Y}|`$ である (`Child.lt_type`、証明済み)。木の階数と Kleene–Brouwer 順序の順序型の一般的な比較は要らない。
- (E4) $`P`$ は算術的な論理式で表され、再帰的で、$`\mathbb N`$ 上の線形順序である (`Order.arithmetic`、`Order.recursive`、`Order.transitive`、`Order.comparable`、証明済み)。論理式の量化子はすべて有界なので、標準モデルでの真偽は原始再帰的な評価関数で決まる (`Decide.Fm.holds_std`)。

### 2.2 供給文 S

$`\mathsf S`$ は次の主張である。

> 集合 $`\alpha \subseteq \mathbb N`$、関係 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、列 $`c : \mathbb N \to \alpha`$ が存在して、次を満たす。
>
> - (S1) $`\prec`$ は $`\alpha`$ の整列順序である。
> - (S2) $`R(k,\eta,a,b)`$ なら $`a \prec b`$ である。$`\eta' \prec \eta`$ かつ $`R(k,\eta,p,q)`$ なら $`R(k,\eta',p,q)`$ である。
> - (S3) 有限反映 `FiniteReflection` が、モデルの中のすべての有限図式について成り立つ。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$ であり、すべての $`k`$ と $`r \le p \lt q`$ について $`R(k, c_r, c_p, c_q)`$ である。

(S1) は $`\Pi^1_1`$ で、残りは算術的なので、$`\mathsf S`$ は $`\Sigma^1_2`$ 文である。Lean では $`\mathsf S`$ を文にせず、$`Z_2`$ のモデルの 4 つの集合 `Supply.Data` と、それが満たす条件 `Supply.Holds` で述べる。(S1) は、推移性と、$`\alpha`$ と交わる集合に $`\prec`$ の極小元があること (整礎性) である。(S3) は、モデルの中の図式 (長さが非標準でもよい) とラベルの関数 (集合) について、1y-wo-por の `FiniteReflection` の仮定から証人の関数があることを述べる (`Supply.Reflection`)。(S1)–(S4) は、組合せの層の入口の定理が要求する 6 つの仮定 (1y-wo-por の [notes/01-design.md](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) の 2.3 節) を、可算な構造について述べたものである。ZFC では、1y-wo-por の $`R`$ と鎖 $`c`$ を $`\rho = \sup_t c_t`$ 未満に制限したものが $`\mathsf S`$ を満たす。

### 2.3 補題 A' (証書): $`Z_2 + \mathsf S`$ のすべてのモデルで $`\mathrm{WO}(P)`$ が成り立つ

**言語.** 補題 A' は二階の言語 `sig` で述べる。$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のモデルからクラスを除いた構造は Goucher の `Z2` のモデルである (`Reduct.reduct_models`、証明済み)。よって、Goucher の z2_eq_bm4 の内部の道具を import して使える。検査器と順序の論理式は、数の変数と集合の変数を持つ小さな言語で書く。原子式には z2_eq_bm4 の対、大小、Gödel の β 関数 (`DiagramColumns`、`DiagramFormula`) を使い、`sig` の論理式への変換と、任意のモデルでの読み取りの補題を持たせる (1-3-2-1)。$`\mathsf S`$ は文にしない。補題 C' は、$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のモデルからクラスを除いた構造に `Supply.Holds` を満たす集合があることを示す。

**証書.** 1 段の補題 `expand_lastRepresentation_lower` (1y-wo-por の [OneY/RootIndexed/ExpansionWellFounded.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/RootIndexed/ExpansionWellFounded.lean)) は、ラベルの型 $`\alpha`$ について一般的である。使う仮定は、推移性、$`R \Rightarrow \prec`$、弱化、有限反映の 4 つだけで、整礎性は使わない。証書の規則を次の 5 つとする。

1. 推移性
2. $`R(k,\eta,a,b)`$ から $`a \prec b`$
3. 弱化
4. 有限反映の 1 回の適用 (新しいラベルの記号を導入する)
5. 仮定 (出発する図式の辺)

この規則で生成した記号の構造 (自由な枠) は 4 つの仮定を満たす。そこに 1 段の補題を適用すると、標準的な $`s`$ と $`N`$ ごとに、$`s[N]`$ の図式の表現と、末尾のラベルが小さくなることの導出が得られる。その導出を書き下したものが証書である。Goucher は BM4 の展開定理を自由な枠に適用して証書を作った。これと同じ方法である。

証書は行の列である (`Cert.Line`)。各行は自由な枠の事実を 1 つ述べ、その前提は前の行の事実から探す。行の番号では指さない。よって、受理される 2 つの列をつないだ列も受理され、自由な枠の導出はすべて証書に書ける (`Cert.certified`)。段の証書 (`Cert.Step`) は、行の列と、新しい図式のラベルとなる項の列からなる。検査器 `Cert.Accept` は、行の列が受理され、その事実の中に、項の列が新しい図式を表現し、末尾のラベルが出発する図式の末尾の生成元より小さいことが含まれるかを調べる。数への符号化では、項を対で、列を β 関数で表す。

**内側.** $`Z_2 + \mathsf S`$ のモデル $`M`$ の中で次を示す。

1. 検査器の健全性 (1-3-4-3-1)。$`D`$ の表現 $`g`$ と、段 $`(D, D')`$ に受理された証書があれば、$`D'`$ の表現 $`g'`$ で、末尾のラベルが $`g`$ の末尾のラベルより $`\prec`$ で小さいものがある。証明は行についての帰納法である。項の符号からラベルへの関数を集合として持ち、有限反映の行で新しい項が現れたときに (S3) で証人を選んで広げる。証書の長さは非標準でもよい (`Sound.sound`、証明済み)。
2. 最小元 (1-3-4-3-2)。集合 $`X`$ が空でなく、$`P`$ の最小元を持たないとする。$`X`$ は $`T`$ の符号でない数を含まない (含めば、その中で最小の数が $`P`$ の最小元になる)。$`L`$ を、部分木が $`X`$ と交わり、それより左に $`X`$ の元がない節点の集合とする。根は $`L`$ に属する。$`L`$ の節点には $`L`$ に属する子がある (なければ、その節点が $`X`$ の最小元になる)。$`Y`$ を、$`L`$ の根でない節点の最後の図式の表現の末尾のラベル全体とする。根の子の図式は (S4) の鎖で表現できるので、$`Y`$ は空でない。1 により、$`Y`$ のどの元にも、それより $`\prec`$ で小さい $`Y`$ の元がある。これは (S1) に反する (`Minimum.minimum`、証明済み)。最小元原理の文の形にしたものが `LemmaA.minimumSentence_true` であり、`theory₃ k` のモデルに移したものが `LemmaA.minimumPrinciple_true` である。

無限の道を作る必要も、Kleene–Brouwer 順序についての一般的な定理も要らない。$`Y`$ の定義は表現の集合についての量化を含むが、$`Z_2`$ の内包公理はすべての論理式について成り立つ。

1-Y の組合せの層 (約 29,000 行) をモデルの内部で証明し直す必要はない。モデルの内部で使うのは、図式と証書の符号だけである。

### 2.4 補題 C': $`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで $`\mathsf S`$ が成り立つ

証明の概略は [upper.md の 5 節](../upper-ja.md#5-補題-c) にある。ここでは形式化の単位に分ける。

1. **R (済).** Lean の $`R`$ は、1y-wo-por の $`R`$ の下向きの半分 $`R^-`$ である。層 $`k`$ の質問は、図式、切れ目、上端への要求の組である (`Supply.DiagOK`)。質問が高さ $`\gamma`$ で成り立つ (`Resemble.Sat`) とは、値が $`\gamma`$ 未満の増加関数で、原子を $`R^-`$ で満たし、要求を上端 $`\gamma`$ の $`R^-`$ で満たすものがあることである。$`R^-(k,\theta,a,b)`$ は、$`\theta \le a \lt b`$ であり、パラメータが $`a`$ 未満で層 $`k`$ の名前付きの根が $`\theta`$ 未満のすべての質問について、高さ $`b`$ で成り立てば高さ $`a`$ でも成り立つことである (`Resemble.Rule`)。1y-wo-por の $`R`$ は $`\Sigma_1`$ 真理の一致を両方向に求めるが、(S2)–(S4) で使うのは $`b`$ から $`a`$ への向きだけである。WO 符号 $`W`$ の上で、鍵 $`(k,\theta,a,b)`$ を $`(b,k,\theta)`$ の辞書式順序で並べ (`Keys`)、z2_eq_bm4 の `DiagramRecursion.history` で再帰する (`Arith.recursion`)。各段が算術的なので $`Z_2`$ のモデルの中で行え、$`\mathsf{ATR}_0`$ の一般論も可算構造の充足関係も要らない。(S1)–(S3) は、すべての $`Z_2`$ のモデルのすべての WO 符号について証明済みである (`Construct.exists_data`、`Construct.holds_of_data`)。
2. **符号に依らないこと.** 始切片が同型な二つの WO 符号の上の $`R^-`$ は、同型で移り合う。これで $`R^-`$ を可算順序数 (z2_eq_bm4 の `OrdinalTypes`) の上の関係として扱える。
3. **補題 D (鎖).** 上端 $`T`$ の良い点を $`\mathrm{Good}_T(\delta) :\iff \forall k\ R^-(k,\delta,\delta,T)`$ とする。$`\delta \lt \delta' \lt T`$ がともに良い点なら、すべての $`k`$ と $`\theta \le \delta`$ について $`R^-(k,\theta,\delta,\delta')`$ である。よって良い点の増加列は (S4) の鎖である。二階の議論である。
4. **補題 E (上端の置き換え).** $`a \lt \tau`$ とし、パラメータが $`a`$ 未満の質問が高さ $`\tau`$ で成り立てば、値が $`a`$ 未満の証人がとれるとする。このとき $`\theta \le x \lt a`$ で $`R^-(k,\theta,x,a) \iff R^-(k,\theta,x,\tau)`$ であり、$`a`$ は上端 $`\tau`$ の良い点である。$`(k,\theta)`$ についての帰納法による。$`\tau`$ が可算順序数の場合と、次の 5 の $`\kappa`$ の場合を、一つの抽象的な補題で扱う。
5. **上端の述語.** $`\kappa`$ を可算順序数全体 ($`\omega_1`$、クラス) とし、$`\mathrm{Top}_k(\theta,x) :\iff R^-(k,\theta,x,\kappa)`$ を $`(k,\theta) \in \omega \times \kappa`$ についての再帰で作る。各段はクラスをパラメータとする $`\Pi^2_0`$ の作用素である。補題 B (第三階の超限再帰) を使う。$`\Pi^2_1`$ 内包公理を使うのはここだけである。
6. **名前 (済).** 項を、最小の証人の高さ $`h_\kappa`$ と $`h_s`$ (上端は $`\kappa`$ か項 $`s`$ の値)、次の良い点 $`\mathrm{next}_\kappa`$ と $`\mathrm{next}_s`$ の 4 つの操作で作る (`Val`)。$`h`$ は「証人の値がすべて $`x`$ 以下になる最小の $`x`$」である。項の値を名前と呼ぶ。名前の順序は、$`\mathrm{Top}`$ をパラメータとする $`\Pi^2_0`$ 内包公理で集合になる。Goucher の z2_eq_bm4 の `FirstGap.firstGap` と `FirstGap.nextNamed` (BM4 の種を選択公理なしに作るのに使われた) により、名前のない最小の可算順序数 $`a`$ があり、名前全体が $`a`$ 未満か、$`a`$ より上に最小の名前 $`b`$ があって $`b`$ 未満の名前は $`a`$ 未満のものだけである。
7. **鎖 (済).** 名前全体が $`a`$ 未満の場合は $`\tau = \kappa`$, $`T = a`$ とし、$`b`$ がある場合は $`\tau = T = b`$ とする。最小の証人の高さには名前があるので、補題 E の仮定が成り立つ。$`a`$ 未満の $`\gamma`$ の次の良い点にも名前があり、$`a`$ 以下なので $`a`$ 未満である。よって $`\mathrm{Good}_T`$ は $`a`$ の下で非有界である。その最初の $`\omega`$ 個を $`c`$ とし、補題 D を使う。$`\alpha`$ と $`\prec`$ は $`T+1`$ の WO 符号からとる。

### 2.5 結合

$`M`$ を `theory₃ 1` のモデルとする。

1. $`M`$ からクラスを除いた構造 $`M_2`$ は $`Z_2`$ のモデルである (`Reduct.reduct_models`)。
2. 2.4 節により、$`M_2`$ に `Supply.Holds` を満たす集合がある。
3. 2.3 節により、$`M_2`$ で $`\mathrm{WO}(P)`$ が成り立つ。
4. 最小元原理は「元を持つ集合には極小元がある」という主張で、集合は $`M`$ と $`M_2`$ で同じなので、$`M`$ で翻訳した $`P`$ の最小元原理が成り立つ (`Reduct.trueIn_minimumPrinciple`)。3 と 4 は `LemmaA.minimumPrinciple_true` で証明済みである。
5. 完全性定理 (`derive₃`) から `theory₃ 1` での導出が得られ、`Presentation₃ 1` の元ができる。
6. (E3) によってその順序型は $`|\text{1-Y}|`$ より大きい。`oneYType_lt_pto₃_of_lt_type` で目標の命題が従う。

1–6 は、補題 C' (`Final.LemmaC`) と展開の整礎性 (`WellFounded Step`) を仮定とした形で証明済みである (`Final.upperBound`)。補題 C' は証明済みなので (`Supplied.lemmaC`)、目標の定理は展開の整礎性だけを仮定とした形で証明済みである (`Supplied.upperBound`)。展開の整礎性は 1y-wo-por の `Por.expansion_wellFounded` で与えられるので、目標の定理は仮定なしに証明済みである (`OneYBounds.upperBound`)。

## 3. 段階

| 段 | 内容 | 見積り (行) | 使える資産 |
|---|---|---|---|
| M0 (済) | `sig₃`、`theory₃`、`Presentation₃`、`pto₃`、標準モデル $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ での健全性、完全性定理の適用、目標の命題の記述 | 464 (実績) | Goucher の論理ライブラリ |
| M1 (済) | 外側: 自由な枠と証書の存在 (E1)、(E2)、(E3)、$`P`$ の算術化と再帰性 (E4)、内部の言語 | 3,571 (実績) | 1y-wo-por の組合せの層、Goucher と hzyhhzy の算術化の道具 |
| M2 (済) | 補題 A' の内側: 二階の言語への縮約、検査器の健全性、最小元の議論 | 1,742 (実績) | Goucher の検査器の健全性の証明 (同じ形) |
| M3 (済) | WO 符号の上の $`R^-`$ の超限再帰と (S1)–(S3) (2.4 節の 1) | 797 (実績) | z2_eq_bm4 の `DiagramRecursion` |
| M4 (済) | 符号に依らないこと、補題 D、補題 E (2.4 節の 2–4) | 689 (実績) | z2_eq_bm4 の `OrdinalChart`、`OrdinalTypes` |
| M5 (済) | 三階の内部の言語、補題 B、上端の述語 (2.4 節の 5) | 1,624 (実績) | `Reduct` の翻訳、M3 の再帰の形 |
| M6 (済) | $`\mathrm{Top}`$ が符号に依らないこと、名前、最初の隙間、鎖、補題 C' (2.4 節の 6、7) | 1,960 (実績) | z2_eq_bm4 の `FirstGap`、`OrdinalTypes` |
| M7 (済) | 結合と目標の定理 | 65 (実績) | 1y-wo-por の `Por.expansion_wellFounded` |

済んだ部分は 11,000 行である。以前の計画では、モデルの内部に $`L`$ を作る段 (15,000–30,000 行) があったが、2.4 節の名前の方法で要らなくなった。

## 4. 依存とライセンス

- z2_eq_bm4 と hzyhhzy の proof-theoretic-ordinal-results には、ライセンスの表示がない。hzyhhzy と同じく、lake の依存として固定した版を取得するだけにし、コードは写さない。
- 1y-wo-por (Apache-2.0。Phyrion のコードの改変を含む) も lake の依存とする。コードを写したり改変したりする場合は、THIRDPARTY.md に出典と著作権表示を書く。
- ツールチェーンは z2_eq_bm4 に合わせて Lean v4.33.0-rc1 にした。1y-wo-por は v4.33.1 と Mathlib v4.33.1 用だが、ZeroY/、OneY/、Por/BMS/ は Lean のコアしか import せず、Por/ の残りは Mathlib の 3 つのモジュール (`Mathlib.Algebra.Order.BigOperators.Group.List`、`Mathlib.Data.List.GetD`、`Mathlib.SetTheory.Cardinal.Regular`) しか import しないので、v4.33.0-rc1 と z2_eq_bm4 の Mathlib (`eba3d88`) でそのまま組めた (確かめた)。依存の版は [lakefile.toml](../lean/lakefile.toml) で固定している (z2_eq_bm4 は `fd800ec`、1y-wo-por は `bc30234`)。

## 5. 未確定の点

| 点 | 内容 |
|---|---|
| `pto₃` が自明でないこと | 標準モデルでの健全性から `pto₃ k` はどの表示の順序型以上でもあるが、表示の例 (たとえば $`\omega`$) はまだ作っていない。M2 と M3 の道具で作れる |

## 6. 次の作業

M0–M7 は済み、上界の形式化は終わった。残るのは 5 節の点である。

Goucher の z2_eq_bm4 の Converse/ (約 12,000 行) は、BM4 について同じ形の議論 (自由に生成した枠、有限の証書、モデルの中での検査器の健全性) を形式化している。ライセンスの表示がないのでコードは写さず、import して使える部分 (たとえば `Source/Constructible/` の原始再帰的な関係の算術化) を使う。

ビルドは `lean/` で `leanman build` (または `lake build`) である。z2_eq_bm4 の Mathlib のキャッシュの取り方は z2_eq_bm4 の README にある。
