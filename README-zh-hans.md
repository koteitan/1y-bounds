[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 序列的序数上下界

1-Y 序列的序数严格介于以下两个理论的证明论序数之间。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|
\lt |\text{1-Y}|
\lt |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

这里 $`|\text{1-Y}|`$ 表示将 1-Y 规则生成的标准序列按字典序排列所得到的序型。
因此，满足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的自然数
**只有 $`k=0`$**。由上述不等式和[证明论序数的单调性](lean/OneYBounds/Ordinal3.lean#L79)可排除所有 $`k \ge 1`$ 的情形。

## 主定理

| 结果 | 命题 | 证明 | 首次收录证明的提交时间（JST） |
|---|---|---|---|
| 1-Y 的下界 | $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert \lt \lvert\text{1-Y}\rvert`$ | [定理 A 的推论和定理 B](lower-zh-hans.md#2-主要结果)（纸面证明） | [2026-12-13 14:08:21](https://github.com/koteitan/1y-bounds/commit/0afbfdbb5ec3c7605b6776daae500e0344c0f46d) |
| 1-Y 的上界 | $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17) | [2026-12-13 23:03:48](https://github.com/koteitan/1y-bounds/commit/09dc27ab862f5fc7d40d207c553cc18901a750f1) |
| 使用两种递归的上界 | $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ | [`Weak.oneY_lt_pto1Y`](lean/OneYBounds/Weak.lean#L377) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 限制层数的上界 | $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert`$ | [`Weak.oneY_le_ptoOmega`](lean/OneYBounds/Weak.lean#L398) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 限制递归长度的上界 | $`\lvert\text{1-Y}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ | [`Plus.oneY_le_ptoPlus`](lean/OneYBounds/Plus.lean#L364) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |

表中的时间是首次收录完整证明的提交时间（日本标准时间）。
这表示证明至迟在该时刻已完成。最后三项证明收录在同一次提交中。

表中所有上界都已在 [Lean](lean/OneYBounds.lean) 中证明。`Weak` 和 `Plus` 是 `OneYBounds` 中的命名空间。
这些证明尚未确定最后两行的不等式是否严格成立。

### 用于上界的各理论之间的关系

根据在[基础理论](pi20-ca0-definition-zh-hans.md) $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上添加的超限递归，可以更细致地比较各个上界。
$`\mathsf{ATR}^3_0`$ 允许三阶超限递归，$`T_{\mathrm{1Y}}`$ 只允许证明 1-Y 上界时用到的两种递归。
$`T_{\lt\omega}`$ 对其中顶端谓词的层数设定有限上限，并为每个上限设置一条公理。
$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 将递归长度限制在 $`\omega_1`$ 以内。定义见[上界证明第 7 节](upper-zh-hans.md)。

| 序数比较 | Lean 定理（从左到右） |
|---|---|
| $`\lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Weak.ptoOmega_le_pto1Y`](lean/OneYBounds/Weak.lean#L408)、[`Weak.pto1Y_le_ptoATR`](lean/OneYBounds/Weak.lean#L416) |
| $`\lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Plus.ptoOmega_le_ptoPlus`](lean/OneYBounds/Plus.lean#L344)、[`Plus.ptoPlus_le_ptoATR`](lean/OneYBounds/Plus.lean#L353) |
| $`\lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`Weak.ptoATR_le_pto₃`](lean/OneYBounds/Weak.lean#L427) |

### 与其他序数记号的比较

结合以下外部 Lean 证明也能得到 $`|Z_2| \lt |\text{1-Y}|`$。这里 $`\operatorname{otp}`$ 表示序型。

| 命题 | 外部 Lean 证明 |
|---|---|
| $`\lvert Z_2\rvert = \operatorname{otp}(\mathrm{BM4})`$ | Goucher [`Z2BM4.z2_eq_bm4`](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46) |
| $`\operatorname{otp}(\mathrm{BM4}) \lt \operatorname{otp}(\mathrm{TBMS}) \lt \lvert\text{1-Y}\rvert \lt \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}})`$ | Phyrion1343 [`OrdinalPTO.comparison`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OrdinalPTO.lean#L33) |

Phyrion1343 还证明了 1-Y 的序型等于一个算术理论的证明论序数。
用 $`F_r`$ 表示第 $`r`$ 层以根为下标的反射公理，则 [`oneY_pto`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OneYTruth/ACA.lean#L22) 的第一个等式可以写成

```math
|\text{1-Y}| = \left|\mathsf{ACA}_0 + \{F_r \mid r \ge 1\}\right|_{\mathrm{WO}}.
```

本仓库的 [`wy-pto/`](wy-pto/README-zh-hans.md) 比较了上表中的 weak-magma ω-Y 与官方 ω-Y。

| 结果 | Lean 定理 |
|---|---|
| 官方与 weak-magma 的序型相等。 | [`WyPto.omegaType_eq_weak`](wy-pto/WyPto/Transfer/Cofinality.lean#L46) |
| 存在从 weak-magma 到官方的共尾序嵌入。 | [`WyPto.weakEmbedding_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L35) |
| 两族种子序列的秩互相共尾。 | [`WyPto.seeds_mutually_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L49) |
| 官方的序型等于在 $`\mathsf{ACA}_0`$ 上加入所有有限键长的有限带反射公理所得理论的 WO-PTO。 | [`WyPto.omegaType_eq_woPTO`](wy-pto/WyPto/Transfer/Cofinality.lean#L64) |

## 1-Y 下界的证明

记标准序列 $`s`$ 的秩为 $`o(s)`$。[使用阶梯映射的纸面证明](lower-zh-hans.md#2-主要结果)给出了每个自然数 $`n`$ 对应的下列估计。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,2,4,\ldots,2^{n+2})) \lt o((1,3)),
\qquad |Z_2| \le o((1,3)) \lt |\text{1-Y}|.
```

其中，通过阶梯映射的转移和保守性论证尚未在 Lean 中形式化。关于展开和阶梯映射的引理还经过了[有限范围内的计算机检验](#计算机检验)。

1. hzyhhzy 在 Lean 中证明了 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$（高度 $`n+1`$ 以下的 BMS 的序型）。Goucher 在 Lean 中证明了整个 BMS 的序数等于 $`|Z_2|`$。hzyhhzy 结合这一结果，在 Lean 中证明了 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$。
2. 本文定义**阶梯映射** $`\mathrm{St}_h`$。它在高度为 $`h`$ 的 BMS 矩阵 $`X`$ 之前放置 $`h-1`$ 个列 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$，并给各列加上 $`(h-1, h-2, \ldots, 0)`$。$`X`$ 的展开 $`X[N]`$ 的像 $`\mathrm{St}_h(X[N])`$ 必定能通过从 $`\mathrm{St}_h(X)`$ 出发的 BMS 展开路径得到。
3. 该路径上的矩阵全都是 Phyrion 的编码 $`D`$ 的像，对应于 one-layer 的 1-Y 序列。对于 one-layer 的序列，1-Y 的展开与 0-Y 的展开一致。Phyrion 在 Lean 中证明了 $`D(E^0_N(s)) = D(s)[N]`$。因此 $`\mathrm{seed}(h+1)`$ 之下的 BMS 下降被转移为 1-Y 中 $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ 之下的下降。对下降的长度作归纳，得到 $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$。
4. 对于 $`\mathcal L_2`$ 的语句，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守扩张（用可定义的类扩张模型）。

## 1-Y 上界的证明

[上界证明](upper-zh-hans.md)构造了一棵由 1-Y 山形图和展开证书组成的序列树，将这棵树的 Kleene–Brouwer 序表示为自然数上的序 $`P`$。

```math
|\text{1-Y}| \lt \operatorname{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

1. 将结果非空的展开对应到树中向子节点的移动，由 [`Child.lt_type`](lean/OneYBounds/Child.lean#L78) 得到左边的不等式。
2. 由 [`Supplied.lemmaC`](lean/OneYBounds/LemmaC.lean#L478) 和 [`LemmaA.minimumPrinciple_true`](lean/OneYBounds/LemmaA.lean#L33) 可知，$`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型都满足 $`P`$ 的最小元原理。[`Final.presentation`](lean/OneYBounds/Final.lean#L29) 利用完备性定理得到形式推导，从而证明右边的不等式。

## 验证 1-Y 上界的 Lean 证明

1-Y 上界的主定理是 [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17)。根据 `UpperBound` 的[定义](lean/OneYBounds/Statement.lean#L30)，对任意证明 `wo`，只要它证明了生成的 1-Y 序列的字典序是良序，就有 `oneYType wo < pto₃ 1`。我们用以下三种方法进行了验证。

1. **主定理陈述的审查。** 让与编写证明者不同的另一个智能体，把陈述中出现的定义一直追溯到 Goucher 的 z2_eq_bm4 和 Mathlib。结果如下。
   - `Presentation₃ k` 是由只对数作量化的可计算序的公式，以及该序的最小元原理在 `theory₃ k` 中的推导所组成的对。它与 Goucher 的 `Presentation` 逐字段形式相同。`pto₃ k` 是其序型的上确界，与 Goucher 的 `z2Ordinal` 形式相同。
   - `UpperBound` 不是空洞的。`wo` 是命题的证明，所以 `oneYType wo` 不依赖于 `wo`，并且存在见证 `Por.generated_strictWellOrder`。
   - 由标准模型中的可靠性（`fullModel₃_models`），各呈示的序实际上是良基的。因此 `pto₃ 1` 不会大于其应有的值。
   - `theory₃ 1` 的公理与 [lower.md](lower-zh-hans.md) 第 1.4 节的定义一致。类型 1 的概括公理的主体公式也允许为 $`\Pi^2_1`$，但它可以由类的概括公理导出，所以即使把主体公式限制为 $`\Pi^2_0`$ 也得到同一个理论（纸面论证）。
   - OneYBounds、1y-wo-por、z2_eq_bm4 中任何地方都没有 `sorry`、`axiom`、`opaque`、`native_decide` 等。`#print axioms` 只给出 `propext`、`Classical.choice`、`Quot.sound`。
   - 1y-wo-por 中 1-Y 的定义与 Phyrion 的 [1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) 一致（差异仅在于命名空间的重命名和证明的修改）。
2. **comparator。** 用 [leanprover/comparator](https://github.com/leanprover/comparator)（面向 Lean v4.33.0-rc1，带 landrun 沙箱）进行了检验。
   - 题目文件只 import `OneYBounds.Statement`，并用 `sorry` 陈述 `OneYBounds.upperBound : UpperBound` 和 `Por.generated_strictWellOrder`。
   - 解答一方是 `OneYBounds.Main`。允许的公理为 `propext`、`Quot.sound`、`Classical.choice`。
   - 结果为“Lean default kernel accepts the solution”。
   - 作为对照，还运行了把语句改为 `pto₃ 0` 的题目（因语句不一致而被拒绝），以及不允许 `Classical.choice` 的设置（因违反公理限制而被拒绝）。
3. **expand 的数值核对。** 把 1y-wo-por 的 [`OneY.Numeric.expandValues`](https://github.com/koteitan/1y-wo-por/blob/e3bf087c937ec02171b761cf9cdf4f73e92b4e62/OneY/Expansion.lean#L51) 编译成 Lean 的可执行文件，与 naruyoko 的 [YNySequence](https://naruyoko.github.io/YNySequence/)（Version 1 (+0.1.1)-a）的 `expand`（用 Node.js 运行 script.js）进行比较。 **首次核对 549 例，追加核对 4,000 例，共 4,549 例，Lean 与 JS 的输出全部一致。**
   - **首次核对**使用从种子 $`(1,m)`$ 展开得到的标准序列作为输入。先仅用 JS 运行以下两组用例（共 171,000 例，含重复）。
     - 从种子 $`(1,2), \dots, (1,8)`$ 经 9 次以内的展开得到的、值不超过 40 且长度不超过 14 的标准序列 1,689 个，与 $`N = 0,1,2,3`$ 组合成的 6,756 例
     - 从种子 $`(1,2), \dots, (1,10)`$ 经 40 次以内的展开得到的、值不超过 10 且长度不超过 12 的标准序列 27,374 个，与 $`N = 0, \dots, 5`$ 组合成的 164,244 例
   - 用 V8 的覆盖率统计，调查了在这 171,000 例中至少被执行过一次的 script.js 代码位置。以下 549 例执行了所有这些位置。
     - 值不超过 5 的序列的 540 例
     - 从值不超过 8 的序列中选出的 7 例
     - $`(1,3,6,8,11)`$ 的 $`N = 0`$ 与 $`(1,3,7,15)`$ 的 $`N = 1`$
   - 首次核对的 549 例中，经 `@[csimp]` 优化的 Lean 用时 14 秒，JS 用时 0.02 秒（Intel Core i7-14700F，WSL2）。
   - **追加核对**的目标是找到能执行到 [`script.js` 第 244 行](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js#L227-L245)的标准序列。首次搜索中没有用例执行到这一行。我们从种子 $`(1,3),(1,4),(1,5)`$ 出发，按广度优先搜索，最多展开 32 次。包括中间序列在内，所有序列的长度均不超过 12，各项的值均不超过 64。
     - 按发现顺序选取前 1,000 个在 $`N = 1`$ 时能执行到第 244 行的不同标准序列，对每个序列分别取 $`N = 0,1,2,3`$ 核对。用 V8 的覆盖率工具运行未经修改的 `script.js`，统计各分支的例数。
     - 还用 [Yukito 版的 Lean 实现](https://github.com/koteitan/1y-expand-equiv/blob/272302f203389abadd98137c12f0de487075febc/Equiv/Yukito.lean#L578)从种子开始复现了所有生成路径，确认 4,000 例的输出均与 JS 一致。
   - 在 Lean 一侧，后继的情形，以及相对于 bad root 所在层 $`K`$ 的 $`k \lt K`$、$`k = K`$、$`k \gt K`$ 这 3 种层的构造方式，全部都被执行到了。
   - **计算的加速。** `expandValues` 将层和山脉的行表示为不保存值的函数。因此，层数（序列的最大值）每增加 1，计算时间约变为 3 倍（$`(1,2,4,8,9)`$ 的 $`N = 0`$ 在 170 秒内算不完）。
     - 在核对中，把 `rows` 和 `layers` 替换为将列 $`0, \dots, c`$ 制成表来计算的版本 `rowsFast`、`layersFast`。
     - 替换使用了 `@[csimp]`。这是只替换编译后代码的机制，并且已在 Lean 中证明了与原定义相等的定理 `rows_eq_rowsFast`、`layers_eq_layersFast`。定义与证明没有改动。
     - 替换只在为此次核对准备的工作副本中进行，没有放入 1y-wo-por。
     - 首次核对中的 547 例（值不超过 8）也用未优化的版本计算过，两个版本的输出逐字节一致。

### 数值核对的分支与例数

**除标有 ⛔️ 的 7 个分支外，表中每个分支都至少有 10 例通过核对。** 仅在追加核对中，就有 145 个不同的标准序列执行了 v 记法分支。

一个标准序列和一个展开参数 $`N`$ 组成一个用例。同一用例无论执行同一分支多少次，包括在递归调用中执行，都只计 1 例。

| script.js 的分支 | 行号 | 例数（共 4,549 例） |
|---|---:|---:|
| 后继（末尾没有父项） | 181 | 140 |
| 极限（末尾有父项） | 183 | 4,409 |
| 极限 › yamakazi（对角线的末尾为 1） | 193 | 4,409 |
| 极限 › funka（递归地展开对角线） | 203 | 580 |
| 极限 › 固定了父项的元素的传递（v 记法） | 141 | 581 |
| 制作副本（N ≥ 1） | 227 | 3,307 |
| 副本 › 升序 | 257 | 3,307 |
| 升序 › Bb | 260 | 3,005 |
| 升序 › Bb › bad root 的列 | 263 | 3,005 |
| 升序 › Bb › 其他列 | 265 | 3,002 |
| ⛔️ 升序 › Bb › 找不到父项 | 273 | 0 |
| 升序 › Br replace | 281 | 3,307 |
| 升序 › Br replace › funka 时 bad root 的列 | 284 | 435 |
| 升序 › Br replace › 其他列 | 286 | 3,307 |
| 升序 › Br replace › 找不到父项 | 294 | 3,155 |
| 升序 › Br extend | 302 | 435 |
| 升序 › Br extend › funka 时 bad root 的列 | 305 | 435 |
| ⛔️ 升序 › Br extend › 其他列 | 307 | 0 |
| 升序 › Br extend › 找不到父项 | 315 | 435 |
| 升序 › Be | 324 | 3,259 |
| ⛔️ 升序 › Be › funka 时 bad root 的列 | 327 | 0 |
| 升序 › Be › 其他列 | 329 | 3,259 |
| 升序 › Be › 找不到父项 | 337 | 3,259 |
| 副本 › 非升序 | 348 | 3,002 |
| ⛔️ 非升序 › bad root 的列的警告 | 347 | 0 |
| ⛔️ 非升序 › 添加新的段 | 349 | 0 |
| ⛔️ 非升序 › bad root 的列 | 355 | 0 |
| 非升序 › 其他列 | 357 | 3,002 |
| 非升序 › 找不到父项 | 365 | 3,002 |
| 升序判定时 bad root 所在段的对应位置为空 | 244 | 3,000 |
| 从山脉还原为序列 › 值已存在 | 385 | 4,545 |
| 从山脉还原为序列 › 由左上与父项计算 | 386 | 3,271 |
| ⛔️ 异常“Mountain not complete” | 388 | 0 |

- funka 在递归展开对角线时也会执行 yamakazi，因此 yamakazi 的例数与极限的例数相同。
- Bb、Br replace、Br extend、Be 是 `script.js` 注释中的名称。

#### 执行到第 244 行的例子

**在 bad root 所在列与被切除的列之间，可能有列达不到 bad root 所在的段。** 追加核对的 1,000 个标准序列中，958 个在最外层调用中执行到第 244 行，42 个仅在展开对角线的递归调用中执行到该行。$`N = 0`$ 时不生成副本，会跳过这项判定，因此表中计为 3,000 例。

例如，从种子 $`(1,3)`$ 出发，依次使用展开参数 `4,1,1,1,0,1,1,0,1,0,1,0,1,1,1,0`，得到标准序列 $`(1,2,4,8,9,8)`$。列和段都从 0 开始编号，用 `.` 表示空位，山脉如下。

```text
列号     0  1  2  3  4  5
第3段    .  .  .  1  .  1
第2段    .  .  1  2  .  2
第1段    .  1  2  4  1  4
第0段    1  2  4  8  9  8
```

bad root 位于第 2 段的第 2 列，切除的是第 5 列。第 2 段只有第 2、3、5 列，所以判定第 4 列时会执行第 244 行的 `isAscending=false`。取 $`N = 1`$ 展开，得到 $`(1,2,4,8,9,7,12,13)`$。

#### 例数为 0 的分支

以下说明标有 ⛔️ 的 7 个分支为何不会执行。这些论证来自对 `script.js` 的分析，未经机器检验。

- **Br extend › 其他列（第 307 行）** 进入 Br extend 的只有 bad root 的列，进入其中 else 的只有 yamakazi 的时候。在 yamakazi 中 `cutHeight` 与 `badRootHeight` 相等，所以 Br extend 的行范围为空。
- **Be › funka 时 bad root 的列（第 327 行）** 在 funka 中 `badRootHeight` 是 bad root 的列的最上段，所以在 bad root 的列上 Be 的行范围为空。
- **非升序 › bad root 的列的警告（第 347 行）、非升序 › bad root 的列（第 355 行）** bad root 的段包含 bad root 的列，所以在 bad root 的列上，升序判定在第一步就为真。
- **非升序 › 添加新的段（第 349 行）** 行号小于 `seamHeight`，而 `seamHeight` 不超过切割后的段数，所以该段已经存在。
- **Bb › 找不到父项（第 273 行）** 被复制元素的父项，位于原来的列，或位于同一轮（对 bad root 的列则是前一轮）复制出的列中。该列中已经有同一段的元素。
- **异常“Mountain not complete”（第 388 行）** 在复制出的列的每一段之上都会生成下一段。各列副本的最上段是从原列的最上段复制来的，所以没有父项。

#### Lean 中的情形划分

在全部 4,409 个极限用例中，最外层调用为 yamakazi 时均有 $`K = 0`$，为 funka 时均有 $`K \ge 1`$。

| Lean 的情形划分 | 例数（共 4,549 例） |
|---|---:|
| 后继（没有 bad root） | 140 |
| bad root 的层 $`K = 0`$ | 3,829 |
| bad root 的层 $`K \ge 1`$（存在 $`k \lt K`$ 的层） | 580 |
| 存在 $`k \gt K`$ 的层 | 4,409 |
| bad root 的行 $`d = 0`$ | 954 |
| bad root 的行 $`d \ge 1`$ | 3,455 |

## 计算机检验

只需 Node.js 即可运行。不使用外部包。

```sh
sh tools/run-all.sh                 # 以默认范围运行全部检验
node tools/check-simulation.js 1 3 8 3   # h=1..3，8 列以下，展开的参数不超过 3
node tools/check-engine.js PATH/TO/engine.js 6 7 3   # 与 Phyrion 的 y1/engine.js 核对
```

| 脚本 | 检验的命题 |
|---|---|
| `tools/check-engine.js` | 本文的 1-Y 实现与 [Phyrion 的 y1/engine.js](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/y1/engine.js) 一致 |
| `tools/check-onelayer.js` | 对 one-layer 序列，1-Y 的展开 = 0-Y 的展开；one-layer 在展开下保持 |
| `tools/check-onelayer-desc.js` | 对 $`(1,2,\ldots,2^m)`$ 的后代，同样的命题 |
| `tools/check-seeds.js` | $`(1,3)[m] = (1,2,\ldots,2^m)`$、$`D(1,2,\ldots,2^m) = R_m`$、$`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$ |
| `tools/check-stair-any.js` | 阶梯映射的引理（对任意矩阵） |
| `tools/check-simulation.js` | 对每个生成矩阵 $`X`$，从 $`\mathrm{St}_h(X)`$ 到 $`\mathrm{St}_h(X[N])`$ 的路径，以及该路径每一步向 1-Y 的转移 |

结果在 `results/` 中。全部失败数为 0。范围见 [lower.md 第 6 节](lower-zh-hans.md#6-计算机检验)。

## 文件

- [lean/OneYBounds.lean](lean/OneYBounds.lean) 导入 1-Y 上界的 Lean 证明，并列出各定理依赖的公理。
- [lower-zh-hans.md](lower-zh-hans.md) 给出下界的证明和检验范围，[upper-zh-hans.md](upper-zh-hans.md) 解释上界的证明。
- [wy-pto/README-zh-hans.md](wy-pto/README-zh-hans.md) 给出 ω-Y 的主定理和构建方法。
- [形式化计划](docs/plan-zh-hans.md)和[进度记录](docs/task-zh-hans.md)记录了 1-Y 证明的各个阶段。
- `map.html`：从 PrSS 到 WBM 的定义日期与强度的图。公开版本见 [koteitan.github.io/1y-bounds/map.html?lang=zh-hans](https://koteitan.github.io/1y-bounds/map.html?lang=zh-hans)
- `tools/bms.js`：BM4（按照 Goucher 的参考定义的实现）
- `tools/oney.js`：1-Y 序列（Phyrion 定义的独立实现）
- `tools/zeroy.js`：0-Y 的编码 $`D`$ 与解码 $`F`$
- `tools/staircase.js`：阶梯映射 $`\mathrm{St}_h`$ 与 $`R_m`$
- `tools/check-*.js`：检验
- `results/`：检验的输出

## 参考文献

- hzyhhzy, *proof-theoretic-ordinal-results*: <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
- A. P. Goucher, *z2_eq_bm4*: <https://github.com/apgoucher/z2_eq_bm4>
- Phyrion, *1Y-Well-Ordering-Lean*（1-Y 的定义、良序性的 Lean 证明、0-Y 与 BMS 的同构）：<https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
- Phyrion, 1-Y 良基性在 ZFC 中的证明：<https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
- koteitan, *1y-wo-por*（1-Y 山脉定义的解说）：<https://github.com/koteitan/1y-wo-por>
- R. Hunter: <https://arxiv.org/abs/2307.04606>
- MathOverflow 518288: <https://mathoverflow.net/q/518288>
