[← Back](../README-zh-hans.md) | [Chinese (Simplified)](task-zh-hans.md) | [Chinese (Traditional)](task-zh-hant.md) | [English](task.md) | [Japanese](task-ja.md) | [Korean](task-ko.md)

# 进度

- 🚨 1 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - 🚨 1-1 下界 $`|Z_2| \lt |\text{1-Y}|`$
    - ✅️ 1-1-1 下界中使用的已知定理
      <details><summary>子项 8 行，全部 ✅️</summary>

      - ✅️ 1-1-1-1 $`(G, \lt_{\mathrm{lex}})`$ 是良序
      - ✅️ 1-1-1-2 在 $`G`$ 上 $`\lt_{\mathrm{lex}}`$ 与 $`\prec^+`$ 一致
      - ✅️ 1-1-1-3 若 $`s \ne \emptyset`$ 则 $`E_N(s) \lt_{\mathrm{lex}} s`$
      - ✅️ 1-1-1-4 $`E_N(s)`$ 的山脉的规范重构
      - ✅️ 1-1-1-5 $`F(D(s)) = s`$
      - ✅️ 1-1-1-6 $`D(E^0_N(s)) = D(s)[N]`$
      - ✅️ 1-1-1-7 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$
      - ✅️ 1-1-1-8 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$

      </details>
    - 🚨 1-1-2 定理 A $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$
      - 🚨 1-1-2-1 引理 3.1 对 one-layer 的序列，1-Y 与 0-Y 的展开一致
      - 🚨 1-1-2-2 引理 3.2 前缀列的链
      - 🚨 1-1-2-3 引理 3.3 阶梯映射的链
      - 🚨 1-1-2-4 引理 3.4 下降路径
      - 🚨 1-1-2-5 命题 3.5 $`\mathrm{St}_h(X[N])`$ 可以从 $`\mathrm{St}_h(X)`$ 经 1 次以上的展开得到
      - 🚨 1-1-2-6 引理 3.6 种子等式
      - 🚨 1-1-2-7 引理 3.7 $`F`$ 把 BMS 的展开路径转移为 1-Y 的展开路径
    - 🚨 1-1-3 $`o(q_{n+2}) \lt o((1,3)) \lt |\text{1-Y}|`$
  - 🚨 1-2 定理 B $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$
    - 🚨 1-2-1 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$
    - 🚨 1-2-2 对 $`\mathcal L_2`$ 的语句，$`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守扩张
  - ✅️ 1-3 上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
    <details><summary>子项 4 行，全部 ✅️</summary>

    - ✅️ 1-3-1 若呈示的序型大于 $`|\text{1-Y}|`$，则 $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$
      <details><summary>子项 2 行，全部 ✅️</summary>

      - ✅️ 1-3-1-1 在标准模型中 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的公理成立
      - ✅️ 1-3-1-2 被呈示的序是良基的

      </details>
    - ✅️ 1-3-2 $`P`$ 是由算术公式表示的递归线性序
      <details><summary>子项 4 行，全部 ✅️</summary>

      - ✅️ 1-3-2-1 用内部语言书写的公式，在任何模型中都能按其含义读取
      - ✅️ 1-3-2-2 被接受的证书的编码在标准模型中满足检验器的公式
      - ✅️ 1-3-2-3 $`P`$ 是线性序
      - ✅️ 1-3-2-4 $`P`$ 是递归的

      </details>
    - ✅️ 1-3-3 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$
      <details><summary>子项 4 行，全部 ✅️</summary>

      - ✅️ 1-3-3-1 在 $`G`$ 中若 $`t \lt_{\mathrm{lex}} s`$，则对某个 $`N`$ 有 $`t \le_{\mathrm{lex}} s[N]`$
        <details><summary>子项 2 行，全部 ✅️</summary>

        - ✅️ 1-3-3-1-1 1-Y 的单步展开关系是良基的
        - ✅️ 1-3-3-1-2 在 $`G`$ 上 $`\lt_{\mathrm{lex}}`$ 与 $`\prec^+`$ 一致

        </details>
      - ✅️ 1-3-3-2 在每个节点之下都有对应于每次展开的子节点的良序，其序型大于 $`|\text{1-Y}|`$
      - ✅️ 1-3-3-3 每一步都有被接受的证书
        <details><summary>子项 2 行，全部 ✅️</summary>

        - ✅️ 1-3-3-3-1 在自由框架中展开的末尾标签下降
          <details><summary>子项 1 行，全部 ✅️</summary>

          - ✅️ 1-3-3-3-1-1 由 4 个假设得出展开的末尾标签下降

          </details>
        - ✅️ 1-3-3-3-2 在自由框架中可推导的事实可以写成证书

        </details>
      - ✅️ 1-3-3-4 在 $`P`$ 中子节点小于父节点

      </details>
    - ✅️ 1-3-4 $`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash \mathrm{WO}(P)`$
      <details><summary>子项 5 行，全部 ✅️</summary>

      - ✅️ 1-3-4-1 在三阶算术的语言中完备性定理成立
      - ✅️ 1-3-4-2 从 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型中去掉类所得的结构是 $`Z_2`$ 的模型
        <details><summary>子项 1 行，全部 ✅️</summary>

        - ✅️ 1-3-4-2-1 把二阶公式翻译到三阶语言，真假不变

        </details>
      - ✅️ 1-3-4-3 引理 A' 在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$
        <details><summary>子项 2 行，全部 ✅️</summary>

        - ✅️ 1-3-4-3-1 被接受的证书在模型中把表示转移为末尾标签更小的表示
        - ✅️ 1-3-4-3-2 若 $`P`$ 有没有最小元的子集，则存在没有 $`\prec`$ 最小元的标签集合

        </details>
      - ✅️ 1-3-4-4 引理 C' 在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中 $`\mathsf S`$
        <details><summary>子项 9 行，全部 ✅️</summary>

        - ✅️ 1-3-4-4-1 在良序的编码上由超限递归确定 $`R`$
        - ✅️ 1-3-4-4-2 $`R`$ 满足 $`R \Rightarrow \prec`$ 与弱化
        - ✅️ 1-3-4-4-3 $`R`$ 满足有限反射
        - ✅️ 1-3-4-4-4 $`R`$ 不依赖于 WO 编码的选取
        - ✅️ 1-3-4-4-5 引理 D 上端 $`\beta`$ 的好点的递增序列构成链
        - ✅️ 1-3-4-4-6 引理 E 能在小于 $`\nu`$ 处取得见证的上端可以替换为 $`\nu`$
        - ✅️ 1-3-4-4-7 上端谓词 $`\mathrm{Top}`$ 存在
          <details><summary>子项 1 行，全部 ✅️</summary>

          - ✅️ 1-3-4-4-7-1 引理 B 在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 中可以进行第三阶的超限递归

          </details>
        - ✅️ 1-3-4-4-8 存在没有名称的最小的可数序数 $`\nu_0`$
        - ✅️ 1-3-4-4-9 某个上端 $`\beta`$ 的好点在 $`\nu_0`$ 之下无界

        </details>
      - ✅️ 1-3-4-5 最小元原理的语句经翻译真假不变

      </details>

    </details>
- 🚨 2 上界 Lean 证明的验证
  - ✅️ 2-1 主定理 `UpperBound` 的陈述表达了 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - ✅️ 2-2 comparator 接受主定理 `UpperBound` 的证明
  - 🚨 2-3 对 script.js 中每个可到达的分支，都存在使 Lean 与 YNySequence 的展开一致的输入
    - ✅️ 2-3-1 在 549 例经过的 26 个分支上，Lean 与 YNySequence 的展开一致
    - ✅️ 2-3-2 标有 ⛔️ 的 7 个分支对任何输入都不会被执行
    - 🚨 2-3-3 升序判定时 bad root 所在段的对应位置为空的分支，对任何输入都不会被执行
- ✅️ 3 $`|\text{1-Y}| \lt |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  <details><summary>子项 3 行，全部 ✅️</summary>

  - ✅️ 3-1 引理 C' 在 $`T_{\mathrm{1Y}}`$ 的所有模型中 $`\mathsf S`$ 成立
  - ✅️ 3-2 $`T_{\mathrm{1Y}}`$ 的公理都是 $`\mathsf{ATR}^3_0`$ 的公理
  - ✅️ 3-3 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型都是 $`\mathsf{ATR}^3_0`$ 的模型

  </details>

- ✅️ 4 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$
  <details><summary>子项 4 行，全部 ✅️</summary>

  - ✅️ 4-1 引理 A' 在 $`Z_2 + \mathsf S_L`$ 的所有模型中 $`\mathrm{WO}(P_L)`$
  - ✅️ 4-2 引理 C' 在 $`T_{\lt\omega}`$ 的所有模型中 $`\mathsf S_L`$ 成立
  - ✅️ 4-3 种子 $`(1, m+1)`$ 在 1-Y 中的秩小于 $`\mathrm{otp}(P_{L(m)})`$
  - ✅️ 4-4 $`T_{\mathrm{1Y}}`$ 的所有模型都是 $`T_{\lt\omega}`$ 的模型

  </details>

- ✅️ 5 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$
  <details><summary>子项 4 行，全部 ✅️</summary>

  - ✅️ 5-1 $`\mathrm{VC}`$ 的递归沿着长度为 $`\omega`$ 的序 $`\lhd_{\mathrm{layer}}`$
  - ✅️ 5-2 在 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的所有模型中 $`\theta^{\le L}_{\mathrm{Top}}`$ 的递归成立
  - ✅️ 5-3 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的所有模型都是 $`T_{\lt\omega}`$ 的模型
  - ✅️ 5-4 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的公理是 $`\mathsf{ATR}^3_0`$ 的公理

  </details>

## 规则

- 一个命题写成一行。
- 已证明为 ✅️，未证明为 🚨，进行中为 🚨🤖。
- 已证明是指已在 Lean 中不用 `sorry` 证明。也包括在所依赖的仓库中的证明。
- 在 2 的树的各行中，✅️ 表示验证已完成。验证的方法与结果见 README 的“上界 Lean 证明的验证”一节。
- 子项全部变为 ✅️ 的命题，折叠其子项。若父项本身还有工作，则父项仍为 🚨。
- 除简洁的命题名外，禁止用圆括号写注释或备忘。不要把这里当作备忘录。以用户能简洁地确认进度为最优先。
