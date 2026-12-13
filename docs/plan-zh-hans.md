[← Back](../README-zh-hans.md) | [Chinese (Simplified)](plan-zh-hans.md) | [Chinese (Traditional)](plan-zh-hant.md) | [English](plan.md) | [Japanese](plan-ja.md) | [Korean](plan-ko.md)

# upper.md 的形式化计划

**状态。** M0（语言、理论、序数的定义与目标定理的陈述）、M1（外部的 (E1)–(E4) 与内部语言）、M2（引理 A'）、M3（WO 编码上的 $`R`$ 与 (S1)–(S3)）、M4（不依赖于编码、引理 D、引理 E）、M5（三阶的内部语言、引理 B、上端谓词 $`\mathrm{Top}`$）、M6（名称、第一个空隙、链、引理 C'）已完成。M7（结合）也已完成。引理 C' 已被证明（`Supplied.lemmaC`），目标定理 `UpperBound` 已不带假设地被证明（`OneYBounds.upperBound`）。进度见 [task.md](task-zh-hans.md)。Lean 代码在 [lean/](../lean/) 中。以下其余部分是计划。本文写出用 Lean 证明 [upper.md](../upper-zh-hans.md) 的上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ 的计划。证明论序数使用与 Goucher 和 hzyhhzy 相同的定义。

## 0. 摘要

- 目标是证明第 1 节的命题 `UpperBound`。$`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ 通过把 Goucher 对 $`|Z_2|`$ 的定义推广到三阶语言来定义。
- 证明与 Goucher 一样经由完备性定理。证明在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中，某个递归序 $`P`$ 的最小元原理成立。$`P`$ 的序型取为不小于 $`|\text{1-Y}|+1`$。
- 把旧版 upper.md 的概要在三处改组为便于形式化的形式。upper.md 已按改组后的形式重写。

| 部分 | 旧版 upper.md | 本计划 |
|---|---|---|
| 语义层 | $`L_{\omega_1}`$ 上的真值塔、Skolem 闭包、Mostowski 坍缩 | 序数上的关系 $`R`$（[1y-wo-por](https://github.com/koteitan/1y-wo-por) 中基于 patterns of resemblance 的语义层） |
| 引理 A | 在模型内部重新证明组合层 | 证书（Goucher 的方法）。在模型内部只证明检验器的可靠性 |
| 供给语句 | 序列 $`(\alpha_n)`$ 与塔的编码 | 只陈述标签结构 $`(\alpha, \prec, R, c)`$ 的存在的语句 |

- 规模估计为 6 万至 12 万行（第 3 节）。作为比较，Goucher 的 z2_eq_bm4 是 46,027 行。

## 1. 目标定理

Goucher 的逻辑库（[z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)）是多类别的一阶逻辑。强完备性定理以接受签名符号的编码（`SymbolCoding`）的一般形式被证明（[NativeCompleteness.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/NativeCompleteness.lean)）。在二阶算术的签名 `sig`（类别为数与集合）之外，添加三阶的签名。

| 名称 | 内容 |
|---|---|
| `sig₃` | 类别为数、集合、类 3 种。函数为 $`0, S, +, \cdot`$。关系为“数 $`\in`$ 集合”与“集合 $`\in`$ 类”2 种 |
| `theory₃ k` | [lower.md 第 1.4 节](../lower-zh-hans.md#14-理论与证明论序数) 中 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的公理 |
| `Presentation₃ k` | Goucher 的 `Presentation` 的字段（算术比较公式、递归性、传递性、可比较性），以及最小元原理在 `theory₃ k` 中的 Hilbert 推导 |
| `pto₃ k` | 遍及全体 `Presentation₃ k` 的序型的上确界。它就是 $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ |
| `oneYType wo` | 全体生成的 1-Y 序列 `GeneratedExpr` 在字典序 `GeneratedLt` 下的序型。定义在 1y-wo-por 的 [OneY/Dynamics.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/Dynamics.lean) 中（Phyrion 的定义） |

`Presentation₃` 与 hzyhhzy 的 `FragmentPresentation`（[Fragment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Fragment.lean)）形式相同。但没有 $`Z_2`$ 推导的字段。比较公式用 `sig` 书写，再用 `Reduct.formula` 翻译到 `sig₃`（2.3 节）。最小元原理的语句对“数 $`\in`$ 集合”关系使用 z2_eq_bm4 的 `minimumSentence`。

```lean
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1
```

`wo` 由 1y-wo-por 的 `generated_strictWellOrder expansion_wellFounded` 给出。这与 Goucher 的 `bm4Type wo` 形式相同。

Lean 文件如下（共 12,000 行）。都不含 `sorry`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。

| 文件 | 内容 |
|---|---|
| [Theory3.lean](../lean/OneYBounds/Theory3.lean) | `sig₃`、$`\Pi^2_k`$ 公式 `Pi2`、`theory₃ k`、公理在标准模型 `fullModel₃` 中成立（`fullModel₃_models`）、完备性定理的应用 `derive₃` |
| [Ordinal3.lean](../lean/OneYBounds/Ordinal3.lean) | `Presentation₃ k`、由可靠性得到的良基性、`pto₃ k`、`pto₃` 的单调性 |
| [Statement.lean](../lean/OneYBounds/Statement.lean) | `oneYType`、`UpperBound`、最后一步的引理 `oneYType_lt_pto₃_of_lt_type` |
| [Rank.lean](../lean/OneYBounds/Rank.lean) | (E2) `Gen.exists_le_expand`、序型的比较 `oneYType_lt_type` |
| [Free.lean](../lean/OneYBounds/Free.lean) | 自由框架（`Term`、`Fact`、`Derives`）、其有限反射 `finiteReflection`、自由框架中的 (E1) `step` |
| [Cert.lean](../lean/OneYBounds/Cert.lean) | 证书的行 `Line`、检验器 `Valid` 与 `Accept`、自由框架的推导可以写成证书 `certified`、每一步都有被接受的证书 `exists_accept` |
| [Reduct.lean](../lean/OneYBounds/Reduct.lean) | 从 `sig` 到 `sig₃` 的翻译 `formula` 及真假的一致 `satisfies_formula`、去掉类的结构 `reduct`、它是 Goucher 的 `Z2` 的模型 `reduct_models`、最小元原理语句的转移 `trueIn_minimumPrinciple` |
| [Arith.lean](../lean/OneYBounds/Arith.lean) | 用 de Bruijn 编号书写变量的内部语言（`Tm`、`Fm`）、语义 `Fm.holds`、向 `sig` 公式的转换与读取 `Fm.read`、$`Z_2`$ 模型中的概括、归纳法、最小数原理 |
| [ModelArith.lean](../lean/OneYBounds/ModelArith.lean) | $`Z_2`$ 模型中加法与序的性质、配对与 β 函数的值的上界 |
| [Code.lean](../lean/OneYBounds/Code.lean) | 图式、项、事实、行、证书到数的编码，标准模型 `Std` |
| [Form.lean](../lean/OneYBounds/Form.lean) | 配对的分解与序列读取的公式（量词全部有界），以及在任何模型中都成立的语义引理 |
| [Check.lean](../lean/OneYBounds/Check.lean) | 检验器的公式 `accept` 及其语义 `Accept`（`holds_accept`） |
| [CheckStd.lean](../lean/OneYBounds/CheckStd.lean) | 被接受的证书的编码在标准模型中满足检验器的公式 `accept_code` |
| [Tree.lean](../lean/OneYBounds/Tree.lean) | 树 $`T`$ 的节点的公式 `node`、Kleene–Brouwer 序 `kb`、序 $`P`$ 的公式 `ord`，以及它们的语义 |
| [TreeStd.lean](../lean/OneYBounds/TreeStd.lean) | 在标准模型中 $`P`$ 是严格线性序（`ord_irrefl`、`ord_trans`、`ord_total`）、子节点的存在 `exists_child` |
| [ArithFree.lean](../lean/OneYBounds/ArithFree.lean) | 把没有集合变量的公式写成算术公式 `Fm.writeA`、具有两个自由变量的形式 `Fm.twoF` |
| [Decide.lean](../lean/OneYBounds/Decide.lean) | 有界公式的求值 `Fm.evalL` 是原始递归的，且与标准模型中的真假一致 |
| [Order.lean](../lean/OneYBounds/Order.lean) | $`P`$ 的比较公式 `formula` 是算术的（`arithmetic`）、递归的（`recursive`），并且是线性序（`transitive`、`comparable`） |
| [Child.lean](../lean/OneYBounds/Child.lean) | 节点与序列的对应 `SeqNode`、根之下的种子节点 `start`、子节点 `child`、比较公式为 `formula` 的呈示的序型大于 $`|\text{1-Y}|`$ `lt_type` |
| [Supply.lean](../lean/OneYBounds/Supply.lean) | 供给语句的集合 `Data`（标签、$`\prec`$、$`R`$、链）与 (S1)–(S4) `Holds` |
| [SoundForm.lean](../lean/OneYBounds/SoundForm.lean) | 可靠性归纳的不变条件 `qF`、用概括构造的集合的公式及其语义 |
| [Sound.lean](../lean/OneYBounds/Sound.lean) | 检验器的可靠性 `sound`：被接受的证书把表示转移为末尾标签更小的表示 |
| [MinForm.lean](../lean/OneYBounds/MinForm.lean) | 表示 `repF`、最左路径的节点 `pathF`、末尾标签的集合 `yF` 的公式及其语义 |
| [Minimum.lean](../lean/OneYBounds/Minimum.lean) | 最小元的论证：最左路径的子节点 `path_child`、$`Y`$ 非空 `y_nonempty`、$`Y`$ 向下延伸 `y_step`、最小元的存在 `minimum` |
| [LemmaA.lean](../lean/OneYBounds/LemmaA.lean) | 引理 A'：$`Z_2`$ 的模型 `minimumSentence_true` 与 `theory₃ k` 的模型的约化 `minimumPrinciple_true` 中 $`P`$ 的最小元原理 |
| [Final.lean](../lean/OneYBounds/Final.lean) | 引理 C' 的陈述 `LemmaC`、以它为假设的 $`P`$ 的呈示 `presentation`、以引理 C' 与展开的良基性为假设的目标定理 `upperBound` |
| [Recursion.lean](../lean/OneYBounds/Recursion.lean) | 由内部语言的公式给出的局部算子沿良基编码的超限递归 `recursion`（使用 z2_eq_bm4 的 `DiagramRecursion.history`） |
| [Keys.lean](../lean/OneYBounds/Keys.lean) | $`R`$ 的递归的键 $`(k, \eta, a, b)`$、$`(b, k, \eta)`$ 的字典序的编码 `keyCode`、其良基性 `minimum` |
| [Resemble.lean](../lean/OneYBounds/Resemble.lean) | 询问的满足 `Sat`、递归的一步 `Rule`（2.4 节的 $`R^-`$）、它只读取键以下的部分 `keyRule_local` |
| [Construct.lean](../lean/OneYBounds/Construct.lean) | 每个 WO 编码的供给语句的集合 `exists_data`，以及它满足 (S1)–(S3) `holds_of_data` |
| [Good.lean](../lean/OneYBounds/Good.lean) | 好点 `Good`、引理 D `chain_rule`、由好点的递增序列得出供给语句成立 `holds_of_good`、引理 E `replace`、可数上端的情形 `good_top` |
| [Transport.lean](../lean/OneYBounds/Transport.lean) | 询问的满足与参数沿初始段的同构 `PIso` 转移（`sat_along`、`params_along`）、$`R^-`$ 经同构相互对应 `transport` |
| [Arith3.lean](../lean/OneYBounds/Arith3.lean) | 三阶的内部语言（`Fm3`，具有类的量词与“集合 $`\in`$ 类”）、语义 `Fm3.holds`、向 `sig₃` 的转换与读取、由 $`\Pi^2_1`$ 概括公理得到的集合与类的概括（`setOf`、`classOf`） |
| [ClassRec.lean](../lean/OneYBounds/ClassRec.lean) | 引理 B：沿类上的良基序、以类为参数的 $`\Pi^2_0`$ 算子的递归 `exists_fix` |
| [CodeForm.lean](../lean/OneYBounds/CodeForm.lean) | 关于 WO 编码的公式（良序 `woF`、初始段的同构 `initIsoF`、`Below`、递归的不动点 `fixF`），以及用集合表示组 $`(l, V, a, b)`$ 的编码 `Enc` |
| [Top.lean](../lean/OneYBounds/Top.lean) | 上端谓词：在类上端的满足 `SatK`、阶段的公式 `StageTop`、阶段的序 `LtTop` 的传递性与良基性、阶段只读取前面的阶段 `stage_local`、$`\mathrm{Top}`$ 的存在 `exists_top` |
| [TopIso.lean](../lean/OneYBounds/TopIso.lean) | $`\mathrm{Top}`$ 不依赖于编码：初始段同构的编码同时属于 $`\mathrm{Top}`$ `mem_of_topR` |
| [Val.lean](../lean/OneYBounds/Val.lean) | 项的值：4 种项（见证的高度 $`h_\kappa`$ 与 $`h_s`$、下一个好点 $`\mathrm{next}_\kappa`$ 与 $`\mathrm{next}_s`$）的阶段公式 `StageVal`、由引理 B 得到的值的类 `exists_val`、值在初始段同构的意义下唯一 `val_unique` |
| [Names.lean](../lean/OneYBounds/Names.lean) | 名称 `Raw`、没有名称的最小的序型 $`\nu_0`$ 与情形 (a)、(b) `gap`、各操作的值的存在（`val_winK`、`val_winS`、`val_goodK`、`val_goodS`） |
| [Assemble.lean](../lean/OneYBounds/Assemble.lean) | 沿见证的初始段同构的转移 `transfer`、$`R^-`$ 的编码的替换（`fix_agree`、`sat_fix`）、好点的递增序列 `chain` |
| [LemmaC.lean](../lean/OneYBounds/LemmaC.lean) | 引理 C' `lemmaC`：情形 (a) `caseA`（引理 E）、情形 (b) `caseB`（`good_top`）。只以展开的良基性为假设的目标定理 `upperBound` |
| [Main.lean](../lean/OneYBounds/Main.lean) | 使用 1y-wo-por 的 `Por.expansion_wellFounded` 的、不带假设的目标定理 `upperBound`，及其序型形式 `generated_lt_pto₃` |
| [Weak.lean](../lean/OneYBounds/Weak.lean) | 递归公理 `recSentence`，理论 `theoryATR`（$`\mathsf{ATR}^3_0`$）、`theory1Y`（$`T_{\mathrm{1Y}}`$）、`theoryOmega`（$`T_{\lt\omega}`$），它们的序数 `ptoIn`，以及不等式 `oneY_lt_pto1Y`、`pto1Y_le_ptoATR`、`ptoATR_le_pto₃`、`oneY_le_ptoOmega`、`ptoOmega_le_pto1Y` |
| [Layer.lean](../lean/OneYBounds/Layer.lean) | 层以 $`L`$ 为界的序 $`P_L`$（`ordLFm`）及其表示，关于 $`P_L`$ 的引理 A' `minimumPrincipleL_true`，种子的秩小于 $`\mathrm{otp}(P_{L(m)})`$ `typein_seed_lt_type` |
| [Plus.lean](../lean/OneYBounds/Plus.lean) | 块序 $`\lhd^c_{\omega_1}`$ `LtBlock`，用长度为 $`\omega_1`$ 的递归构造 $`\mathrm{Top}`$ 的一层 `step`，直到层 $`L`$ 的 $`\mathrm{Top}`$ `exists_topL`，理论 `theoryPlus`（$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$）以及不等式 `ptoOmega_le_ptoPlus`、`ptoPlus_le_ptoATR`、`oneY_le_ptoPlus` |

## 2. 证明的形式

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

### 2.1 序 P

令 $`T`$ 为以下有限序列 $`\sigma`$ 全体构成的树。

```math
\sigma = \bigl(D_0, (D_1, c_1), \ldots, (D_j, c_j)\bigr)
```

这里 $`D_i`$ 是非空的图式（1y-wo-por 的 `Diagram`），$`c_i`$ 是作为步 $`(D_{i-1}, D_i)`$ 的证书而被检验器 `Cert.Accept` 接受的对象（2.3 节）。在到数的编码中，序列的项取为对 $`(D_i, c_i)`$（其中 $`c_0 = 0`$），序列的编码取为长度与 β 函数编码组成的对中最小的那个（`Tree.node`）。1-Y 的展开不出现在树的定义中。$`P`$ 是把 $`T`$ 的 Kleene–Brouwer 序转移到整个 $`\mathbb N`$ 上所得的序。不是 $`T`$ 的编码的数全都放在 $`T`$ 的编码之下，它们之间按数的大小排列。根（空序列）成为最大元。

称节点 $`\sigma \in T`$ 承载序列 $`s`$，是指 $`\sigma`$ 的最后一个图式是 $`s`$ 的图式 `exprDiagram s`。空序列由所有不是 $`T`$ 的编码的数承载。

在外部（Lean 的类型论）中证明以下内容。

- (E1) 对非空序列 $`s`$ 与 $`N`$，若 $`s[N]`$ 非空，则步 $`(\texttt{exprDiagram}\ s, \texttt{exprDiagram}\ s[N])`$ 有被接受的证书（`Cert.exists_accept`，已证明）。不需要出发点的序列是生成序列这一假设。因此，对承载 $`s`$ 的节点，存在承载 $`s[N]`$ 的子节点，或者存在不是 $`T`$ 的编码的数。
- (E2) 在 $`G`$ 中若 $`t \lt_{\mathrm{lex}} s`$，则对某个 $`N`$ 有 $`t \le_{\mathrm{lex}} s[N]`$。这由 1y-wo-por 的 `generated_exprLt_iff`（在 $`G`$ 上 $`\lt_{\mathrm{lex}}`$ 与经展开的可达性一致）得出。因此 $`T`$ 的根的秩不小于 $`|\text{1-Y}|`$。已在 Lean 中证明（`Gen.exists_le_expand`）。
- (E3) 在 $`P`$ 中子节点小于父节点，不是 $`T`$ 的编码的数小于任何节点。在每个节点之下都有对应于每次展开的子节点的良序，其序型大于 $`|\text{1-Y}|`$（`oneYType_lt_type`，已证明）。因此 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$（`Child.lt_type`，已证明）。不需要树的秩与 Kleene–Brouwer 序的序型之间的一般比较。
- (E4) $`P`$ 由算术公式表示，是递归的，并且是 $`\mathbb N`$ 上的线性序（`Order.arithmetic`、`Order.recursive`、`Order.transitive`、`Order.comparable`，已证明）。公式的量词全都有界，所以标准模型中的真假由原始递归的求值函数决定（`Decide.Fm.holds_std`）。

### 2.2 供给语句 S

$`\mathsf S`$ 是以下命题。

> 存在集合 $`\alpha \subseteq \mathbb N`$、关系 $`{\prec} \subseteq \alpha^2`$、$`R \subseteq \mathbb N \times \alpha^3`$、序列 $`c : \mathbb N \to \alpha`$，满足以下条件。
>
> - (S1) $`\prec`$ 是 $`\alpha`$ 的良序。
> - (S2) 若 $`R(k,\eta,a,b)`$，则 $`a \prec b`$。若 $`\eta' \prec \eta`$ 且 $`R(k,\eta,p,q)`$，则 $`R(k,\eta',p,q)`$。
> - (S3) 有限反射 `FiniteReflection` 对模型中的所有有限图式成立。
> - (S4) $`c_0 \prec c_1 \prec \cdots`$，并且对所有 $`k`$ 与 $`r \le p \lt q`$ 有 $`R(k, c_r, c_p, c_q)`$。

(S1) 是 $`\Pi^1_1`$ 的，其余是算术的，所以 $`\mathsf S`$ 是 $`\Sigma^1_2`$ 语句。在 Lean 中不把 $`\mathsf S`$ 写成语句，而是用 $`Z_2`$ 模型的 4 个集合 `Supply.Data` 及其满足的条件 `Supply.Holds` 来陈述。(S1) 是传递性，以及与 $`\alpha`$ 相交的集合有 $`\prec`$ 的极小元（良基性）。(S3) 陈述：对模型中的图式（长度可以是非标准的）与标签的函数（集合），由 1y-wo-por 的 `FiniteReflection` 的假设可得见证函数的存在（`Supply.Reflection`）。(S1)–(S4) 是把组合层的入口定理所要求的 6 个假设（1y-wo-por 的 [notes/01-design.md](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) 的 2.3 节）针对可数结构陈述出来的形式。在 ZFC 中，把 1y-wo-por 的 $`R`$ 与链 $`c`$ 限制到小于 $`\rho = \sup_t c_t`$ 的部分，就满足 $`\mathsf S`$。

### 2.3 引理 A'（证书）：在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$ 成立

**语言。** 引理 A' 用二阶语言 `sig` 陈述。从 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型中去掉类所得的结构是 Goucher 的 `Z2` 的模型（`Reduct.reduct_models`，已证明）。因此可以 import 并使用 Goucher 的 z2_eq_bm4 的内部工具。检验器与序的公式用一个具有数变量与集合变量的小语言书写。原子公式使用 z2_eq_bm4 的配对、大小比较、Gödel 的 β 函数（`DiagramColumns`、`DiagramFormula`），并配备向 `sig` 公式的转换以及在任意模型中读取的引理（1-3-2-1）。不把 $`\mathsf S`$ 写成语句。引理 C' 证明，从 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型中去掉类所得的结构中存在满足 `Supply.Holds` 的集合。

**证书。** 单步引理 `expand_lastRepresentation_lower`（1y-wo-por 的 [OneY/RootIndexed/ExpansionWellFounded.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/RootIndexed/ExpansionWellFounded.lean)）对标签的类型 $`\alpha`$ 是一般的。所用的假设只有传递性、$`R \Rightarrow \prec`$、弱化、有限反射这 4 个，不使用良基性。证书的规则取为以下 5 条。

1. 传递性
2. 由 $`R(k,\eta,a,b)`$ 得 $`a \prec b`$
3. 弱化
4. 有限反射的 1 次应用（引入新的标签符号）
5. 假设（出发图式的边）

用这些规则生成的符号结构（自由框架）满足 4 个假设。对它应用单步引理，就对每个标准的 $`s`$ 与 $`N`$ 得到 $`s[N]`$ 的图式的表示，以及末尾标签变小的推导。把该推导写下来就是证书。Goucher 把 BM4 的展开定理应用于自由框架来构造证书。这是同样的方法。

证书是行的序列（`Cert.Line`）。每一行陈述自由框架的 1 个事实，其前提从前面各行的事实中查找。不用行号指定。因此，把两个被接受的序列连接起来的序列也被接受，自由框架的推导都可以写成证书（`Cert.certified`）。步的证书（`Cert.Step`）由行的序列，以及作为新图式的标签的项的序列组成。检验器 `Cert.Accept` 检查行的序列是否被接受，以及其事实中是否包含：项的序列表示新图式，并且末尾标签小于出发图式的末尾生成元。在到数的编码中，项用配对表示，序列用 β 函数表示。

**内部。** 在 $`Z_2 + \mathsf S`$ 的模型 $`M`$ 中证明以下内容。

1. 检验器的可靠性（1-3-4-3-1）。若有 $`D`$ 的表示 $`g`$ 以及步 $`(D, D')`$ 的被接受的证书，则存在 $`D'`$ 的表示 $`g'`$，其末尾标签按 $`\prec`$ 小于 $`g`$ 的末尾标签。证明是对行的归纳。把从项的编码到标签的函数作为集合持有，当有限反射的行中出现新的项时，用 (S3) 选取见证来扩展。证书的长度可以是非标准的（`Sound.sound`，已证明）。
2. 最小元（1-3-4-3-2）。设集合 $`X`$ 非空，且没有 $`P`$ 的最小元。$`X`$ 不含不是 $`T`$ 的编码的数（若含有，则其中最小的数就是 $`P`$ 的最小元）。令 $`L`$ 为这样的节点的集合：其子树与 $`X`$ 相交，且在它左边没有 $`X`$ 的元素。根属于 $`L`$。$`L`$ 的节点有属于 $`L`$ 的子节点（若没有，则该节点就是 $`X`$ 的最小元）。令 $`Y`$ 为 $`L`$ 的非根节点的最后一个图式的表示的末尾标签全体。根的子节点的图式可以用 (S4) 的链表示，所以 $`Y`$ 非空。由 1，$`Y`$ 的每个元素都有按 $`\prec`$ 比它更小的 $`Y`$ 的元素。这与 (S1) 矛盾（`Minimum.minimum`，已证明）。写成最小元原理语句形式的是 `LemmaA.minimumSentence_true`，转移到 `theory₃ k` 的模型的是 `LemmaA.minimumPrinciple_true`。

既不需要构造无穷路径，也不需要关于 Kleene–Brouwer 序的一般定理。$`Y`$ 的定义含有对表示的集合的量化，但 $`Z_2`$ 的概括公理对所有公式成立。

不需要在模型内部重新证明 1-Y 的组合层（约 29,000 行）。在模型内部使用的只有图式与证书的编码。

### 2.4 引理 C'：在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中 $`\mathsf S`$ 成立

证明的概要见 [upper.md 第 5 节](../upper-zh-hans.md#5-引理-c)。这里把它分成形式化的单元。

1. **R（已完成）。** Lean 的 $`R`$ 是 1y-wo-por 的 $`R`$ 的向下的一半 $`R^-`$。层 $`k`$ 的询问是图式、切口、对上端的要求组成的组（`Supply.DiagOK`）。称询问在高度 $`\gamma`$ 成立（`Resemble.Sat`），是指存在值小于 $`\gamma`$ 的递增函数，它以 $`R^-`$ 满足原子，并以上端 $`\gamma`$ 的 $`R^-`$ 满足要求。$`R^-(k,\theta,a,b)`$ 是指 $`\theta \le a \lt b`$，并且对参数小于 $`a`$、层 $`k`$ 的具名的根小于 $`\theta`$ 的所有询问，若在高度 $`b`$ 成立，则在高度 $`a`$ 也成立（`Resemble.Rule`）。1y-wo-por 的 $`R`$ 要求 $`\Sigma_1`$ 真值在两个方向上一致，但 (S2)–(S4) 中使用的只有从 $`b`$ 到 $`a`$ 的方向。在 WO 编码 $`W`$ 上，把键 $`(k,\theta,a,b)`$ 按 $`(b,k,\theta)`$ 的字典序排列（`Keys`），用 z2_eq_bm4 的 `DiagramRecursion.history` 递归（`Arith.recursion`）。每个阶段都是算术的，所以可以在 $`Z_2`$ 的模型中进行，既不需要 $`\mathsf{ATR}_0`$ 的一般理论，也不需要可数结构的满足关系。(S1)–(S3) 已对所有 $`Z_2`$ 模型的所有 WO 编码证明（`Construct.exists_data`、`Construct.holds_of_data`）。
2. **不依赖于编码。** 初始段同构的两个 WO 编码上的 $`R^-`$ 经同构相互对应。由此可以把 $`R^-`$ 当作可数序数（z2_eq_bm4 的 `OrdinalTypes`）上的关系处理。
3. **引理 D（链）。** 定义上端 $`T`$ 的好点为 $`\mathrm{Good}_T(\delta) :\iff \forall k\ R^-(k,\delta,\delta,T)`$。若 $`\delta \lt \delta' \lt T`$ 都是好点，则对所有 $`k`$ 与 $`\theta \le \delta`$ 有 $`R^-(k,\theta,\delta,\delta')`$。因此好点的递增序列是 (S4) 的链。这是二阶的论证。
4. **引理 E（上端的替换）。** 设 $`a \lt \tau`$，并假设参数小于 $`a`$ 的询问若在高度 $`\tau`$ 成立，就能取到值小于 $`a`$ 的见证。则当 $`\theta \le x \lt a`$ 时 $`R^-(k,\theta,x,a) \iff R^-(k,\theta,x,\tau)`$，并且 $`a`$ 是上端 $`\tau`$ 的好点。对 $`(k,\theta)`$ 归纳。$`\tau`$ 为可数序数的情形与下面 5 中 $`\kappa`$ 的情形，用同一个抽象的引理处理。
5. **上端谓词。** 令 $`\kappa`$ 为可数序数的全体（$`\omega_1`$，类），用关于 $`(k,\theta) \in \omega \times \kappa`$ 的递归构造 $`\mathrm{Top}_k(\theta,x) :\iff R^-(k,\theta,x,\kappa)`$。每个阶段是以类为参数的 $`\Pi^2_0`$ 算子。使用引理 B（第三阶的超限递归）。使用 $`\Pi^2_1`$ 概括公理的只有这里。
6. **名称（已完成）。** 项用以下 4 种操作构造（`Val`）：最小见证的高度 $`h_\kappa`$ 与 $`h_s`$（上端为 $`\kappa`$ 或项 $`s`$ 的值），以及下一个好点 $`\mathrm{next}_\kappa`$ 与 $`\mathrm{next}_s`$。$`h`$ 是“使见证的值全都不超过 $`x`$ 的最小的 $`x`$”。项的值称为名称。名称的序由以 $`\mathrm{Top}`$ 为参数的 $`\Pi^2_0`$ 概括公理构成集合。由 Goucher 的 z2_eq_bm4 中的 `FirstGap.firstGap` 与 `FirstGap.nextNamed`（曾用于不用选择公理构造 BM4 的种子），存在没有名称的最小的可数序数 $`a`$，并且要么名称全都小于 $`a`$，要么在 $`a`$ 之上存在最小的名称 $`b`$，且小于 $`b`$ 的名称只有小于 $`a`$ 的那些。
7. **链（已完成）。** 名称全都小于 $`a`$ 时令 $`\tau = \kappa`$, $`T = a`$；存在 $`b`$ 时令 $`\tau = T = b`$。最小见证的高度有名称，所以引理 E 的假设成立。小于 $`a`$ 的 $`\gamma`$ 的下一个好点也有名称，且不超过 $`a`$，所以小于 $`a`$。因此 $`\mathrm{Good}_T`$ 在 $`a`$ 之下无界。取其最初的 $`\omega`$ 个作为 $`c`$，并使用引理 D。$`\alpha`$ 与 $`\prec`$ 取自 $`T+1`$ 的 WO 编码。

### 2.5 结合

设 $`M`$ 为 `theory₃ 1` 的模型。

1. 从 $`M`$ 中去掉类所得的结构 $`M_2`$ 是 $`Z_2`$ 的模型（`Reduct.reduct_models`）。
2. 由 2.4 节，$`M_2`$ 中存在满足 `Supply.Holds` 的集合。
3. 由 2.3 节，在 $`M_2`$ 中 $`\mathrm{WO}(P)`$ 成立。
4. 最小元原理是“有元素的集合有极小元”这一命题，而集合在 $`M`$ 与 $`M_2`$ 中相同，所以在 $`M`$ 中翻译后的 $`P`$ 的最小元原理成立（`Reduct.trueIn_minimumPrinciple`）。3 与 4 已由 `LemmaA.minimumPrinciple_true` 证明。
5. 由完备性定理（`derive₃`）得到 `theory₃ 1` 中的推导，从而得到 `Presentation₃ 1` 的元素。
6. 由 (E3)，其序型大于 $`|\text{1-Y}|`$。由 `oneYType_lt_pto₃_of_lt_type` 得出目标命题。

1–6 已以引理 C'（`Final.LemmaC`）与展开的良基性（`WellFounded Step`）为假设的形式证明（`Final.upperBound`）。由于引理 C' 已被证明（`Supplied.lemmaC`），目标定理已以只假设展开的良基性的形式证明（`Supplied.upperBound`）。展开的良基性由 1y-wo-por 的 `Por.expansion_wellFounded` 给出，所以目标定理已不带假设地被证明（`OneYBounds.upperBound`）。

## 3. 阶段

| 阶段 | 内容 | 估计（行） | 可用资源 |
|---|---|---|---|
| M0（已完成） | `sig₃`、`theory₃`、`Presentation₃`、`pto₃`、在标准模型 $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ 中的可靠性、完备性定理的应用、目标命题的陈述 | 464（实际） | Goucher 的逻辑库 |
| M1（已完成） | 外部：自由框架与证书的存在 (E1)、(E2)、(E3)、$`P`$ 的算术化与递归性 (E4)、内部语言 | 3,571（实际） | 1y-wo-por 的组合层、Goucher 与 hzyhhzy 的算术化工具 |
| M2（已完成） | 引理 A' 的内部：向二阶语言的约化、检验器的可靠性、最小元的论证 | 1,742（实际） | Goucher 的检验器可靠性的证明（同样的形式） |
| M3（已完成） | WO 编码上 $`R^-`$ 的超限递归与 (S1)–(S3)（2.4 节的 1） | 797（实际） | z2_eq_bm4 的 `DiagramRecursion` |
| M4（已完成） | 不依赖于编码、引理 D、引理 E（2.4 节的 2–4） | 689（实际） | z2_eq_bm4 的 `OrdinalChart`、`OrdinalTypes` |
| M5（已完成） | 三阶的内部语言、引理 B、上端谓词（2.4 节的 5） | 1,624（实际） | `Reduct` 的翻译、M3 的递归形式 |
| M6（已完成） | $`\mathrm{Top}`$ 不依赖于编码、名称、第一个空隙、链、引理 C'（2.4 节的 6、7） | 1,960（实际） | z2_eq_bm4 的 `FirstGap`、`OrdinalTypes` |
| M7（已完成） | 结合与目标定理 | 65（实际） | 1y-wo-por 的 `Por.expansion_wellFounded` |

已完成的部分为 11,000 行。以前的计划中有在模型内部构造 $`L`$ 的阶段（15,000–30,000 行），但由于 2.4 节的名称方法，它已不再需要。

## 4. 依赖与许可证

- z2_eq_bm4 与 hzyhhzy 的 proof-theoretic-ordinal-results 没有许可证声明。与 hzyhhzy 一样，只作为 lake 依赖获取固定的版本，不复制代码。
- 1y-wo-por（Apache-2.0。含有对 Phyrion 代码的修改）也作为 lake 依赖。若复制或修改代码，则在 THIRDPARTY.md 中写明出处与版权声明。
- 工具链按照 z2_eq_bm4 采用 Lean v4.33.0-rc1。1y-wo-por 面向 v4.33.1 与 Mathlib v4.33.1，但 ZeroY/、OneY/、Por/BMS/ 只 import Lean 核心，Por/ 的其余部分只 import Mathlib 的 3 个模块（`Mathlib.Algebra.Order.BigOperators.Group.List`、`Mathlib.Data.List.GetD`、`Mathlib.SetTheory.Cardinal.Regular`），所以用 v4.33.0-rc1 与 z2_eq_bm4 的 Mathlib（`eba3d88`）可以直接构建（已确认）。依赖的版本在 [lakefile.toml](../lean/lakefile.toml) 中固定（z2_eq_bm4 为 `fd800ec`，1y-wo-por 为 `bc30234`）。

## 5. 未确定之处

| 项目 | 内容 |
|---|---|
| `pto₃` 非平凡 | 由标准模型中的可靠性，`pto₃ k` 不小于任何呈示的序型，但呈示的例子（例如 $`\omega`$）还没有构造。可以用 M2 与 M3 的工具构造 |

## 6. 下一步工作

M0–M7 已完成，上界的形式化已结束。剩下的是第 5 节中的项目。

Goucher 的 z2_eq_bm4 的 Converse/（约 12,000 行）对 BM4 形式化了同样形式的论证（自由生成的框架、有限的证书、模型中检验器的可靠性）。由于没有许可证声明，不复制代码，而是使用可以 import 的部分（例如 `Source/Constructible/` 中原始递归关系的算术化）。

构建方法是在 `lean/` 中执行 `leanman build`（或 `lake build`）。z2_eq_bm4 的 Mathlib 缓存的获取方法见 z2_eq_bm4 的 README。
