[← Back](../README-zh-hant.md) | [Chinese (Simplified)](task-zh-hans.md) | [Chinese (Traditional)](task-zh-hant.md) | [English](task.md) | [Japanese](task-ja.md) | [Korean](task-ko.md)

# 進度

- 🚨 1 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - 🚨 1-1 下界 $`|Z_2| \lt |\text{1-Y}|`$
    - ✅️ 1-1-1 下界中使用的已知定理
      <details><summary>子項 8 行，全部 ✅️</summary>

      - ✅️ 1-1-1-1 $`(G, \lt_{\mathrm{lex}})`$ 是良序
      - ✅️ 1-1-1-2 在 $`G`$ 上 $`\lt_{\mathrm{lex}}`$ 與 $`\prec^+`$ 一致
      - ✅️ 1-1-1-3 若 $`s \ne \emptyset`$ 則 $`E_N(s) \lt_{\mathrm{lex}} s`$
      - ✅️ 1-1-1-4 $`E_N(s)`$ 之山的正準重構
      - ✅️ 1-1-1-5 $`F(D(s)) = s`$
      - ✅️ 1-1-1-6 $`D(E^0_N(s)) = D(s)[N]`$
      - ✅️ 1-1-1-7 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$
      - ✅️ 1-1-1-8 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$

      </details>
    - 🚨 1-1-2 定理 A $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$
      - 🚨 1-1-2-1 引理 3.1 在 one-layer 序列上 1-Y 與 0-Y 的展開一致
      - 🚨 1-1-2-2 引理 3.2 前綴行的鏈
      - 🚨 1-1-2-3 引理 3.3 階梯映射的鏈
      - 🚨 1-1-2-4 引理 3.4 下降的路徑
      - 🚨 1-1-2-5 命題 3.5 $`\mathrm{St}_h(X[N])`$ 可由 $`\mathrm{St}_h(X)`$ 經 1 次以上的展開得到
      - 🚨 1-1-2-6 引理 3.6 種子等式
      - 🚨 1-1-2-7 引理 3.7 $`F`$ 把 BMS 的展開路徑轉移為 1-Y 的展開路徑
    - 🚨 1-1-3 $`o(q_{n+2}) \lt o((1,3)) \lt |\text{1-Y}|`$
  - 🚨 1-2 定理 B $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$
    - 🚨 1-2-1 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$
    - 🚨 1-2-2 對 $`\mathcal L_2`$ 的語句而言 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ 是 $`Z_2`$ 的保守擴張
  - ✅️ 1-3 上界 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
    <details><summary>子項 4 行，全部 ✅️</summary>

    - ✅️ 1-3-1 若呈示的序型大於 $`|\text{1-Y}|`$，則 $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$
      <details><summary>子項 2 行，全部 ✅️</summary>

      - ✅️ 1-3-1-1 在標準模型中 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ 的公理成立
      - ✅️ 1-3-1-2 被呈示的序是良基的

      </details>
    - ✅️ 1-3-2 $`P`$ 是以算術公式表示的遞迴線性序
      <details><summary>子項 4 行，全部 ✅️</summary>

      - ✅️ 1-3-2-1 以內部語言寫成的公式，在任何模型中都依其語意讀取
      - ✅️ 1-3-2-2 被接受之證書的編碼，在標準模型中滿足檢查器的公式
      - ✅️ 1-3-2-3 $`P`$ 是線性序
      - ✅️ 1-3-2-4 $`P`$ 是遞迴的

      </details>
    - ✅️ 1-3-3 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$
      <details><summary>子項 4 行，全部 ✅️</summary>

      - ✅️ 1-3-3-1 在 $`G`$ 中若 $`t \lt_{\mathrm{lex}} s`$，則對某個 $`N`$ 有 $`t \le_{\mathrm{lex}} s[N]`$
        <details><summary>子項 2 行，全部 ✅️</summary>

        - ✅️ 1-3-3-1-1 1-Y 展開之一步的關係是良基的
        - ✅️ 1-3-3-1-2 在 $`G`$ 上 $`\lt_{\mathrm{lex}}`$ 與 $`\prec^+`$ 一致

        </details>
      - ✅️ 1-3-3-2 每個節點之下都有對應各展開之子節點的良序，其序型大於 $`|\text{1-Y}|`$
      - ✅️ 1-3-3-3 每一步都有被接受的證書
        <details><summary>子項 2 行，全部 ✅️</summary>

        - ✅️ 1-3-3-3-1 在自由框架中展開的末尾標籤下降
          <details><summary>子項 1 行，全部 ✅️</summary>

          - ✅️ 1-3-3-3-1-1 由 4 個假設得出展開的末尾標籤下降

          </details>
        - ✅️ 1-3-3-3-2 在自由框架中可推導的事實可以寫成證書

        </details>
      - ✅️ 1-3-3-4 在 $`P`$ 中子節點小於父節點

      </details>
    - ✅️ 1-3-4 $`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash \mathrm{WO}(P)`$
      <details><summary>子項 5 行，全部 ✅️</summary>

      - ✅️ 1-3-4-1 在三階算術的語言中完備性定理成立
      - ✅️ 1-3-4-2 從 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的模型去除類所得的結構是 $`Z_2`$ 的模型
        <details><summary>子項 1 行，全部 ✅️</summary>

        - ✅️ 1-3-4-2-1 把二階公式翻譯到三階語言，真假不變

        </details>
      - ✅️ 1-3-4-3 引理 A' 在 $`Z_2 + \mathsf S`$ 的所有模型中 $`\mathrm{WO}(P)`$
        <details><summary>子項 2 行，全部 ✅️</summary>

        - ✅️ 1-3-4-3-1 被接受的證書在模型中把表示移到末尾標籤較小的表示
        - ✅️ 1-3-4-3-2 若 $`P`$ 有沒有最小元的子集，則存在按 $`\prec`$ 沒有最小元的標籤集合

        </details>
      - ✅️ 1-3-4-4 引理 C' 在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型中 $`\mathsf S`$
        <details><summary>子項 9 行，全部 ✅️</summary>

        - ✅️ 1-3-4-4-1 在良序的編碼上以超限遞迴決定 $`R`$
        - ✅️ 1-3-4-4-2 $`R`$ 滿足 $`R \Rightarrow \prec`$ 與弱化
        - ✅️ 1-3-4-4-3 $`R`$ 滿足有限反射
        - ✅️ 1-3-4-4-4 $`R`$ 不依賴 WO 編碼的取法
        - ✅️ 1-3-4-4-5 引理 D 上端 $`\beta`$ 之好點的遞增序列成為鏈
        - ✅️ 1-3-4-4-6 引理 E 可在小於 $`\nu`$ 處取得見證的上端，可以替換為 $`\nu`$
        - ✅️ 1-3-4-4-7 上端謂詞 $`\mathrm{Top}`$ 存在
          <details><summary>子項 1 行，全部 ✅️</summary>

          - ✅️ 1-3-4-4-7-1 引理 B 在 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 中可以進行第三階的超限遞迴

          </details>
        - ✅️ 1-3-4-4-8 存在沒有名稱的最小可數序數 $`\nu_0`$
        - ✅️ 1-3-4-4-9 某個上端 $`\beta`$ 的好點在 $`\nu_0`$ 之下無界

        </details>
      - ✅️ 1-3-4-5 最小元原理的語句在翻譯下真假不變

      </details>

    </details>
- 🚨 2 上界 Lean 證明的驗證
  - ✅️ 2-1 主定理 `UpperBound` 的陳述表達了 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - ✅️ 2-2 comparator 接受主定理 `UpperBound` 的證明
  - 🚨 2-3 對 script.js 每個可到達的分支，都存在使 Lean 與 YNySequence 之展開一致的輸入
    - ✅️ 2-3-1 在 549 件所經過的 26 個分支上，Lean 與 YNySequence 的展開一致
    - ✅️ 2-3-2 標上 ⛔️ 的 7 個分支，對任何輸入都不會被執行
    - 🚨 2-3-3 升序判定中 bad root 之階的對應位置為空的分支，對任何輸入都不會被執行
- ✅️ 3 $`|\text{1-Y}| \lt |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  <details><summary>子項 3 行，全部 ✅️</summary>

  - ✅️ 3-1 引理 C' 在 $`T_{\mathrm{1Y}}`$ 的所有模型中 $`\mathsf S`$ 成立
  - ✅️ 3-2 $`T_{\mathrm{1Y}}`$ 的公理都是 $`\mathsf{ATR}^3_0`$ 的公理
  - ✅️ 3-3 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 的所有模型都是 $`\mathsf{ATR}^3_0`$ 的模型

  </details>

- ✅️ 4 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$
  <details><summary>子項 4 行，全部 ✅️</summary>

  - ✅️ 4-1 引理 A' 在 $`Z_2 + \mathsf S_L`$ 的所有模型中 $`\mathrm{WO}(P_L)`$
  - ✅️ 4-2 引理 C' 在 $`T_{\lt\omega}`$ 的所有模型中 $`\mathsf S_L`$ 成立
  - ✅️ 4-3 種子 $`(1, m+1)`$ 在 1-Y 中的秩小於 $`\mathrm{otp}(P_{L(m)})`$
  - ✅️ 4-4 $`T_{\mathrm{1Y}}`$ 的所有模型都是 $`T_{\lt\omega}`$ 的模型

  </details>

- ✅️ 5 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$
  <details><summary>子項 4 行，全部 ✅️</summary>

  - ✅️ 5-1 $`\mathrm{VC}`$ 的遞迴沿著長度為 $`\omega`$ 的序 $`\lhd_{\mathrm{layer}}`$
  - ✅️ 5-2 在 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的所有模型中 $`\theta^{\le L}_{\mathrm{Top}}`$ 的遞迴成立
  - ✅️ 5-3 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的所有模型都是 $`T_{\lt\omega}`$ 的模型
  - ✅️ 5-4 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ 的公理是 $`\mathsf{ATR}^3_0`$ 的公理

  </details>

## 規則

- 1 個命題寫成 1 行。
- 已證明為 ✅️，未證明為 🚨，進行中為 🚨🤖。
- 已證明是指在 Lean 中不使用 `sorry` 證明完畢。也包含在依賴之儲存庫中的證明。
- 在 2 之樹的各行中，✅️ 表示驗證已完成。驗證的方法與結果見 README 的「上界 Lean 證明的驗證」一節。
- 子項全部變為 ✅️ 的命題，收合其子項。若父項本身仍有工作，則父項仍為 🚨。
- 禁止使用簡潔命題名以外的圓括號註解或備忘。不要把這裡當作備忘錄使用。最優先的是讓使用者能簡潔地確認進度。
