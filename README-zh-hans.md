[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 序列的序数的上下界：$`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$

## 问题

对于 1-Y 序列（Y 序列）的序数 $`|\text{1-Y}|`$，用与
[hzyhhzy/proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) 相同的方法
（借助 BMS 的行数来度量证明论序数的方法）求出使 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 成立的 $`k`$。
另外，求出使 $`|\text{1-Y}| \lt |\Pi^x_y\text{-}\mathsf{CA}_0|`$ 成立的上界。

## 答案

$`k = 0`$。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o\bigl((1,2,4,\ldots,2^{n+2})\bigr) < o((1,3)),\qquad |\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| .
```

这里 $`o(s)`$ 是 1-Y 的标准序列 $`s`$ 的序数，$`|\text{1-Y}|`$ 是全体标准序列在字典序下的序型。

上界为 $`x = 2`$，$`y = 1`$（已用 Lean 检验）。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

因此，若此概要正确，则满足 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ 的只有 $`k = 0`$，1-Y 的序数位于 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 与 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的证明论序数之间。这个区间很宽（在低一层的类型中相当于 $`\mathsf{ACA}_0`$ 与 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 之间，在 BMS 中相当于全体 2 行矩阵）。详见 [upper.md](upper-zh-hans.md) 的第 7 节。
如果用户本意是 $`\Pi^1_k`$，那么对所有 $`k`$ 都有 $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$。

上界在两个更弱的理论中也成立（已用 Lean 检验；见 [upper-zh-hans.md](upper-zh-hans.md) 第 7 节）：

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

这里 $`\mathsf{ATR}^3_0`$ 是第三阶 $`\mathsf{ATR}_0`$（在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加上沿着对类良基的关系的 $`\Pi^2_0`$ 算子的超限递归），$`T_{\mathrm{1Y}}`$ 是在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上只加上上界证明所用的两个递归的理论。

用数词限制上端谓词的层，得到满足 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$ 的理论 $`T_{\lt\omega}`$（已用 Lean 检验）。第一个 $`\le`$ 是否为严格不等号尚不清楚。$`T_{\lt\omega}`$ 包含于理论 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 中，后者只在 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 上加入长度至多为 $`\omega_1`$ 的递归，是 $`\mathsf{ACA}_0^+`$ 在三阶中的类似物。因此 $`|\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$（已用 Lean 检验）。

## 方法

1. hzyhhzy 在 Lean 中证明了 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$（高度 $`n+1`$ 以下的 BMS 的序型）。Goucher 在 Lean 中证明了整个 BMS 的序数等于 $`|Z_2|`$。hzyhhzy 结合这一结果，在 Lean 中证明了 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$。
2. 本文定义**阶梯映射** $`\mathrm{St}_h`$。它在高度为 $`h`$ 的 BMS 矩阵 $`X`$ 之前放置 $`h-1`$ 个列 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$，并给各列加上 $`(h-1, h-2, \ldots, 0)`$。$`X`$ 的展开 $`X[N]`$ 必定能通过从 $`\mathrm{St}_h(X)`$ 出发的 BMS 展开路径得到。
3. 该路径上的矩阵全都是 Phyrion 的编码 $`D`$ 的像，对应于 one-layer 的 1-Y 序列。对于 one-layer 的序列，1-Y 的展开与 0-Y 的展开一致。Phyrion 在 Lean 中证明了 $`D(E^0_N(s)) = D(s)[N]`$。因此 $`\mathrm{seed}(h+1)`$ 之下的 BMS 下降被转移为 1-Y 中 $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ 之下的下降。对下降的长度作归纳，得到 $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$。
4. 对于 $`\mathcal L_2`$ 的语句，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守扩张（用可定义的类扩张模型）。

上界按以下步骤得到。

1. Phyrion 在 ZFC 中证明了 1-Y 的良基性（纸面证明）。用到强度的只有一个步骤：由 $`L_{\omega_1}`$ 上的真值谓词塔及其上的 Skolem 闭包，构造可数序数的序列 $`\alpha_0 \lt \alpha_1 \lt \cdots`$。后半部分只读取该序列的编码。
2. 本文取表示该序列存在的 $`\Sigma^1_2`$ 语句 $`\mathsf S`$，以概要的形式说明 $`\mathsf{ATR}_0 + \mathsf S`$ 能证明 1-Y 的良基性。
3. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 能证明第三阶的 ATR（类上的超限递归）；利用由它构造的上端谓词，以及名称（项的值）的第一个空隙，可以不用选择公理证明 $`\mathsf S`$。

下界的详细定义与证明见 [lower.md](lower-zh-hans.md)，上界的概要见 [upper.md](upper-zh-hans.md)。$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 的定义见 [pi20-ca0-definition.md](pi20-ca0-definition-zh-hans.md)。

## 哪些已被证明

| 部分 | 状态 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$、$`\sup = \lvert Z_2\rvert`$ | hzyhhzy 与 Goucher 的 Lean 证明 |
| 1-Y 的良序性、规范重构、$`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion 的 Lean 证明 |
| one-layer 引理、阶梯映射的引理、种子等式、组装、$`\Pi^2_0`$ 的保守性 | 本文的纸面证明 + 计算机检验（未在 Lean 中形式化） |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本文的概要（upper.md）。已用 Lean 检验 |
| $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本文的概要（upper.md 第 7 节）。已用 Lean 检验 |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert`$ | 本文的概要（upper.md 第 7 节）。已用 Lean 检验 |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | 本文的概要（upper.md 第 7 节）。已用 Lean 检验 |

## 上界 Lean 证明的验证

Lean 的主定理是 `OneYBounds.upperBound : UpperBound`（[lean/OneYBounds/Main.lean](lean/OneYBounds/Main.lean)）。`UpperBound` 是这样一个命题：“对生成的 1-Y 序列的字典序的良序性的任何证明 `wo`，都有 `oneYType wo < pto₃ 1`”（[lean/OneYBounds/Statement.lean](lean/OneYBounds/Statement.lean)）。我们用以下 3 种方法对此进行了确认。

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
3. **expand 的数值核对。** 把 1y-wo-por 的 `OneY.Numeric.expandValues` 编译成 Lean 的可执行文件，与 naruyoko 的 [YNySequence](https://naruyoko.github.io/YNySequence/)（Version 1 (+0.1.1)-a）的 `expand`（用 Node.js 运行 script.js）进行比较。
   - 输入取为从种子 $`(1,m)`$ 经展开得到的标准序列。首先只用 JS 运行了以下 2 组（共 171,000 例，含重复）。
     - 从种子 $`(1,2), \dots, (1,8)`$ 经 9 次以内的展开得到的、值不超过 40 且长度不超过 14 的标准序列 1,689 个，与 $`N = 0,1,2,3`$ 组合成的 6,756 例
     - 从种子 $`(1,2), \dots, (1,10)`$ 经 40 次以内的展开得到的、值不超过 10 且长度不超过 12 的标准序列 27,374 个，与 $`N = 0, \dots, 5`$ 组合成的 164,244 例
   - 用 V8 的覆盖率统计，调查了在这 171,000 例中至少被执行过一次的 script.js 代码位置。以下 549 例执行了所有这些位置。
     - 值不超过 5 的序列的 540 例
     - 从值不超过 8 的序列中选出的 7 例
     - $`(1,3,6,8,11)`$ 的 $`N = 0`$ 与 $`(1,3,7,15)`$ 的 $`N = 1`$
   - 结果：在全部 549 例中，Lean 与 JS 的输出一致。
   - 运行时间（Intel Core i7-14700F，WSL2）：549 例中，用 csimp 替换后的 Lean 用时 14 秒，JS 用时 0.02 秒。
   - `expand` 的分支中，有 8 个在 171,000 例中都未被执行。其中 7 个可以从代码看出对任何输入都不会被执行（理由写在下表之后）。
   - 在 Lean 一侧，后继的情形，以及相对于 bad root 所在层 $`K`$ 的 $`k \lt K`$、$`k = K`$、$`k \gt K`$ 这 3 种层的构造方式，全部都被执行到了。
   - **计算的加速。** `expandValues` 将层和山脉的行表示为不保存值的函数。因此，层数（序列的最大值）每增加 1，计算时间约变为 3 倍（$`(1,2,4,8,9)`$ 的 $`N = 0`$ 在 170 秒内算不完）。
     - 在核对中，把 `rows` 和 `layers` 替换为将列 $`0, \dots, c`$ 制成表来计算的版本 `rowsFast`、`layersFast`。
     - 替换使用了 `@[csimp]`。这是只替换编译后代码的机制，并且已在 Lean 中证明了与原定义相等的定理 `rows_eq_rowsFast`、`layers_eq_layersFast`。定义与证明没有改动。
     - 替换只在为此次核对准备的工作副本中进行，没有放入 1y-wo-por。
     - 替换后版本的输出，与用未替换版本计算的 547 例（值不超过 8）逐字节相同。

### 数值核对的分支与例数

对 script.js 中 `expand` 的每个分支，统计了执行过该分支内语句的用例数。

| script.js 的分支 | 行号 | 核对的 549 例 |
|---|---:|---:|
| 后继（末尾没有父项） | 181 | 140 |
| 极限（末尾有父项） | 183 | 409 |
| 极限 › yamakazi（对角线的末尾为 1） | 193 | 409 |
| 极限 › funka（递归地展开对角线） | 203 | 16 |
| 极限 › 固定了父项的元素的传递（v 记法） | 141 | 1 |
| 制作副本（N ≥ 1） | 227 | 307 |
| 副本 › 升序 | 257 | 307 |
| 升序 › Bb | 260 | 5 |
| 升序 › Bb › bad root 的列 | 263 | 5 |
| 升序 › Bb › 其他列 | 265 | 2 |
| ⛔️ 升序 › Bb › 找不到父项 | 273 | 0 |
| 升序 › Br replace | 281 | 307 |
| 升序 › Br replace › funka 时 bad root 的列 | 284 | 12 |
| 升序 › Br replace › 其他列 | 286 | 307 |
| 升序 › Br replace › 找不到父项 | 294 | 158 |
| 升序 › Br extend | 302 | 12 |
| 升序 › Br extend › funka 时 bad root 的列 | 305 | 12 |
| ⛔️ 升序 › Br extend › 其他列 | 307 | 0 |
| 升序 › Br extend › 找不到父项 | 315 | 12 |
| 升序 › Be | 324 | 259 |
| ⛔️ 升序 › Be › funka 时 bad root 的列 | 327 | 0 |
| 升序 › Be › 其他列 | 329 | 259 |
| 升序 › Be › 找不到父项 | 337 | 259 |
| 副本 › 非升序 | 348 | 2 |
| ⛔️ 非升序 › bad root 的列的警告 | 347 | 0 |
| ⛔️ 非升序 › 添加新的段 | 349 | 0 |
| ⛔️ 非升序 › bad root 的列 | 355 | 0 |
| 非升序 › 其他列 | 357 | 2 |
| 非升序 › 找不到父项 | 365 | 2 |
| 升序判定时 bad root 所在段的对应位置为空 | 244 | 0 |
| 从山脉还原为序列 › 值已存在 | 385 | 545 |
| 从山脉还原为序列 › 由左上与父项计算 | 386 | 271 |
| ⛔️ 异常“Mountain not complete” | 388 | 0 |

- 例数是至少执行过一次该分支内语句的用例数。在递归调用中执行的情形也计入。用 V8 的覆盖率统计测量。
- funka 的用例在递归展开对角线的过程中也会执行 yamakazi。因此 yamakazi 的例数与极限的例数相同。在最外层调用中成为 yamakazi 的，是 549 例中的 393 例。
- Bb、Br replace、Br extend、Be 是 script.js 注释中的名称。
- 例数为 0 的 8 个分支在 171,000 例中都未被执行。其中标有 ⛔️ 的 7 个，由于以下理由对任何输入都不会被执行。这是阅读 script.js 得出的论证，未经机器检验。
  - Br extend › 其他列（第 307 行）：进入 Br extend 的只有 bad root 的列，进入其中 else 的只有 yamakazi 的时候。在 yamakazi 中 `cutHeight` 与 `badRootHeight` 相等，所以 Br extend 的行范围为空。
  - Be › funka 时 bad root 的列（第 327 行）：在 funka 中 `badRootHeight` 是 bad root 的列的最上段，所以在 bad root 的列上 Be 的行范围为空。
  - 非升序 › bad root 的列的警告（第 347 行）、非升序 › bad root 的列（第 355 行）：bad root 的段包含 bad root 的列，所以在 bad root 的列上，升序判定在第一步就为真。
  - 非升序 › 添加新的段（第 349 行）：行号小于 `seamHeight`，而 `seamHeight` 不超过切割后的段数，所以该段已经存在。
  - Bb › 找不到父项（第 273 行）：被复制元素的父项，位于原来的列，或位于同一轮（对 bad root 的列则是前一轮）复制出的列中。该列中已经有同一段的元素。
  - 异常“Mountain not complete”（第 388 行）：在复制出的列的每一段之上都会生成下一段。各列副本的最上段是从原列的最上段复制来的，所以没有父项。
- 剩下的“升序判定时 bad root 所在段的对应位置为空”（第 244 行）取决于山脉的一个性质：bad root 的列与被切割的列之间的列，是否一定存在于 bad root 的段中。这无法仅由代码决定，尚未确认。

Lean 一侧的情形划分与例数如下。在最外层调用中成为 yamakazi 的用例，在极限的全部 409 例中，都与 Lean 中 bad root 的层为 $`K = 0`$ 的用例一致（funka 对应于 $`K \ge 1`$）。

| Lean 的情形划分 | 核对的 549 例 |
|---|---:|
| 后继（没有 bad root） | 140 |
| bad root 的层 $`K = 0`$ | 393 |
| bad root 的层 $`K \ge 1`$（存在 $`k \lt K`$ 的层） | 16 |
| 存在 $`k \gt K`$ 的层 | 409 |
| bad root 的行 $`d = 0`$ | 402 |
| bad root 的行 $`d \ge 1`$ | 7 |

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

- `lower.md`：下界的定义、定理、证明、检验的范围
- `upper.md`：上界证明的概要
- `docs/plan.md`：用 Lean 形式化上界的计划
- `docs/task.md`：进度树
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
