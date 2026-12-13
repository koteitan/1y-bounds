[← Back](../README-ja.md) | [Chinese (Simplified)](task-zh-hans.md) | [Chinese (Traditional)](task-zh-hant.md) | [English](task.md) | [Japanese](task-ja.md) | [Korean](task-ko.md)

# 進捗

- 🚨 1 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - 🚨 1-1 下界 $`|Z_2| \lt |\text{1-Y}|`$
    - ✅️ 1-1-1 下界で使う既知の定理
      <details><summary>子 8 行、すべて ✅️</summary>

      - ✅️ 1-1-1-1 $`(G, \lt_{\mathrm{lex}})`$ は整列順序
      - ✅️ 1-1-1-2 $`G`$ の上で $`\lt_{\mathrm{lex}}`$ と $`\prec^+`$ は一致する
      - ✅️ 1-1-1-3 $`s \ne \emptyset`$ なら $`E_N(s) \lt_{\mathrm{lex}} s`$
      - ✅️ 1-1-1-4 $`E_N(s)`$ の山の正準再構成
      - ✅️ 1-1-1-5 $`F(D(s)) = s`$
      - ✅️ 1-1-1-6 $`D(E^0_N(s)) = D(s)[N]`$
      - ✅️ 1-1-1-7 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$
      - ✅️ 1-1-1-8 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$

      </details>
    - 🚨 1-1-2 定理 A $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$
      - 🚨 1-1-2-1 補題 3.1 one-layer の列では 1-Y と 0-Y の展開が一致する
      - 🚨 1-1-2-2 補題 3.2 接頭列の鎖
      - 🚨 1-1-2-3 補題 3.3 階段写像の鎖
      - 🚨 1-1-2-4 補題 3.4 降下の道
      - 🚨 1-1-2-5 命題 3.5 $`\mathrm{St}_h(X[N])`$ は $`\mathrm{St}_h(X)`$ から 1 回以上の展開で得られる
      - 🚨 1-1-2-6 補題 3.6 種の等式
      - 🚨 1-1-2-7 補題 3.7 $`F`$ は BMS の展開の道を 1-Y の展開の道に移す
    - 🚨 1-1-3 $`o(q_{n+2}) \lt o((1,3)) \lt |\text{1-Y}|`$
  - 🚨 1-2 定理 B $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$
    - 🚨 1-2-1 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$
    - 🚨 1-2-2 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ は $`\mathcal L_2`$ の文について $`Z_2`$ の保存拡大
  - ✅️ 1-3 上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
    <details><summary>子 4 行、すべて ✅️</summary>

    - ✅️ 1-3-1 表示の順序型が $`|\text{1-Y}|`$ より大きければ $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$
      <details><summary>子 2 行、すべて ✅️</summary>

      - ✅️ 1-3-1-1 標準モデルで $`\Pi^2_k\text{-}\mathsf{CA}_0`$ の公理が成り立つ
      - ✅️ 1-3-1-2 表示された順序は整礎

      </details>
    - ✅️ 1-3-2 $`P`$ は算術的な論理式で表される再帰的な線形順序
      <details><summary>子 4 行、すべて ✅️</summary>

      - ✅️ 1-3-2-1 内部の言語で書いた論理式は、どのモデルでも意味どおりに読める
      - ✅️ 1-3-2-2 受理される証書の符号は、標準モデルで検査器の論理式を満たす
      - ✅️ 1-3-2-3 $`P`$ は線形順序
      - ✅️ 1-3-2-4 $`P`$ は再帰的

      </details>
    - ✅️ 1-3-3 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$
      <details><summary>子 4 行、すべて ✅️</summary>

      - ✅️ 1-3-3-1 $`G`$ で $`t \lt_{\mathrm{lex}} s`$ なら、ある $`N`$ で $`t \le_{\mathrm{lex}} s[N]`$
        <details><summary>子 2 行、すべて ✅️</summary>

        - ✅️ 1-3-3-1-1 1-Y の展開の一歩の関係は整礎
        - ✅️ 1-3-3-1-2 $`G`$ の上で $`\lt_{\mathrm{lex}}`$ と $`\prec^+`$ は一致する

        </details>
      - ✅️ 1-3-3-2 どの節点の下にも展開ごとの子の節点がある整列順序の順序型は $`|\text{1-Y}|`$ より大きい
      - ✅️ 1-3-3-3 どの段にも受理される証書がある
        <details><summary>子 2 行、すべて ✅️</summary>

        - ✅️ 1-3-3-3-1 自由な枠で展開の末尾のラベルが下がる
          <details><summary>子 1 行、すべて ✅️</summary>

          - ✅️ 1-3-3-3-1-1 4 つの仮定から展開の末尾のラベルが下がる

          </details>
        - ✅️ 1-3-3-3-2 自由な枠で導出できる事実は証書に書ける

        </details>
      - ✅️ 1-3-3-4 $`P`$ で子の節点は親の節点より小さい

      </details>
    - ✅️ 1-3-4 $`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash \mathrm{WO}(P)`$
      <details><summary>子 5 行、すべて ✅️</summary>

      - ✅️ 1-3-4-1 三階算術の言語で完全性定理が成り立つ
      - ✅️ 1-3-4-2 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ のモデルからクラスを除いた構造は $`Z_2`$ のモデル
        <details><summary>子 1 行、すべて ✅️</summary>

        - ✅️ 1-3-4-2-1 二階の論理式を三階の言語に翻訳しても真偽は変わらない

        </details>
      - ✅️ 1-3-4-3 補題 A' $`Z_2 + \mathsf S`$ のすべてのモデルで $`\mathrm{WO}(P)`$
        <details><summary>子 2 行、すべて ✅️</summary>

        - ✅️ 1-3-4-3-1 受理された証書は、モデルの中で表現を末尾のラベルが小さい表現に移す
        - ✅️ 1-3-4-3-2 $`P`$ に最小元のない部分集合があれば、$`\prec`$ に最小元のないラベルの集合がある

        </details>
      - ✅️ 1-3-4-4 補題 C' $`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで $`\mathsf S`$
        <details><summary>子 9 行、すべて ✅️</summary>

        - ✅️ 1-3-4-4-1 整列順序の符号の上で超限再帰により $`R`$ が定まる
        - ✅️ 1-3-4-4-2 $`R`$ は $`R \Rightarrow \prec`$ と弱化を満たす
        - ✅️ 1-3-4-4-3 $`R`$ は有限反映を満たす
        - ✅️ 1-3-4-4-4 $`R`$ は WO 符号の取り方に依らない
        - ✅️ 1-3-4-4-5 補題 D 上端 $`\beta`$ の良い点の増加列は鎖になる
        - ✅️ 1-3-4-4-6 補題 E $`\nu`$ 未満に証人がとれる上端は $`\nu`$ に置き換えられる
        - ✅️ 1-3-4-4-7 上端の述語 $`\mathrm{Top}`$ が存在する
          <details><summary>子 1 行、すべて ✅️</summary>

          - ✅️ 1-3-4-4-7-1 補題 B $`\Pi^2_1\text{-}\mathsf{CA}_0`$ で第三階の超限再帰ができる

          </details>
        - ✅️ 1-3-4-4-8 名前のない最小の可算順序数 $`\nu_0`$ がある
        - ✅️ 1-3-4-4-9 ある上端 $`\beta`$ の良い点が $`\nu_0`$ の下で非有界

        </details>
      - ✅️ 1-3-4-5 最小元原理の文は翻訳で真偽が変わらない

      </details>

    </details>
- 🚨 2 上界の Lean 証明の検証
  - ✅️ 2-1 主定理 `UpperBound` の記述は $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ を表す
  - ✅️ 2-2 comparator は主定理 `UpperBound` の証明を受理する
  - 🚨 2-3 script.js の到達しうるどの分岐にも、Lean と YNySequence の展開が一致する入力がある
    - ✅️ 2-3-1 549 件が通る 26 個の分岐で、Lean と YNySequence の展開が一致する
    - ✅️ 2-3-2 ⛔️ を付けた 7 個の分岐は、どの入力でも実行されない
    - 🚨 2-3-3 昇順の判定で bad root の段の該当位置が空になる分岐は、どの入力でも実行されない
- ✅️ 3 $`|\text{1-Y}| \lt |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  <details><summary>子 3 行、すべて ✅️</summary>

  - ✅️ 3-1 補題 C' $`T_{\mathrm{1Y}}`$ のすべてのモデルで $`\mathsf S`$
  - ✅️ 3-2 $`T_{\mathrm{1Y}}`$ の公理は $`\mathsf{ATR}^3_0`$ の公理である
  - ✅️ 3-3 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルは $`\mathsf{ATR}^3_0`$ のモデルである

  </details>

- ✅️ 4 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$
  <details><summary>子 4 行、すべて ✅️</summary>

  - ✅️ 4-1 補題 A' $`Z_2 + \mathsf S_L`$ のすべてのモデルで $`\mathrm{WO}(P_L)`$
  - ✅️ 4-2 補題 C' $`T_{\lt\omega}`$ のすべてのモデルで $`\mathsf S_L`$
  - ✅️ 4-3 1-Y における種 $`(1, m+1)`$ の順位は $`\mathrm{otp}(P_{L(m)})`$ より小さい
  - ✅️ 4-4 $`T_{\mathrm{1Y}}`$ のすべてのモデルは $`T_{\lt\omega}`$ のモデルである

  </details>

- ✅️ 5 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$
  <details><summary>子 4 行、すべて ✅️</summary>

  - ✅️ 5-1 $`\mathrm{VC}`$ の再帰は長さ $`\omega`$ の順序 $`\lhd_{\mathrm{layer}}`$ に沿う
  - ✅️ 5-2 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ のすべてのモデルで $`\theta^{\le L}_{\mathrm{Top}}`$ の再帰
  - ✅️ 5-3 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ のすべてのモデルは $`T_{\lt\omega}`$ のモデルである
  - ✅️ 5-4 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ の公理は $`\mathsf{ATR}^3_0`$ の公理である

  </details>

## ルール

- 1 つの命題を 1 つの行で書く。
- 証明済みは ✅️、未証明は 🚨、作業中は 🚨🤖。
- 証明済みとは、Lean で `sorry` なしに証明されていることである。依存先のリポジトリでの証明も含む。
- 2 の木の行では、✅️ は検証が済んだことを表す。検証の方法と結果は README の「上界の Lean 証明の検証」の節にある。
- 子がすべて ✅️ になった命題は子を閉じる。親単体に作業がある場合は親はまだ 🚨。
- 簡潔な命題名以外の丸括弧による注釈やメモは禁止。ここをメモ代わりに使わない。ユーザーが進捗を簡潔に確認することを最優先とする。
