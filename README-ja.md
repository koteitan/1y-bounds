[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 数列の順序数の上下界: $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$

## 問い

1-Y 数列 (Y 数列) の順序数 $`|\text{1-Y}|`$ について、$`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ となる $`k`$ を、
[hzyhhzy/proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) と同じ方法
(BMS の行数を介して証明論的順序数を測る方法) で求める。
また、$`|\text{1-Y}| \lt |\Pi^x_y\text{-}\mathsf{CA}_0|`$ となる上界を求める。

## 答

$`k = 0`$ である。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o\bigl((1,2,4,\ldots,2^{n+2})\bigr) < o((1,3)),\qquad |\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| .
```

ここで $`o(s)`$ は 1-Y の標準列 $`s`$ の順序数、$`|\text{1-Y}|`$ は標準列全体の辞書式順序の順序型である。

上界は $`x = 2`$, $`y = 1`$ である (Lean で検査済み)。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

よって、この概略が正しければ $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たすのは $`k = 0`$ だけで、1-Y の順序数は $`\Pi^2_0\text{-}\mathsf{CA}_0`$ と $`\Pi^2_1\text{-}\mathsf{CA}_0`$ の証明論的順序数の間にある。この間は広い (一つ下の型では $`\mathsf{ACA}_0`$ と $`\Pi^1_1\text{-}\mathsf{CA}_0`$ の間、BMS では 2 行の行列全体に当たる)。詳しくは [upper.md](upper-ja.md) の 7 節にある。
利用者が $`\Pi^1_k`$ のつもりで書いた場合は、すべての $`k`$ で $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$ が成り立つ。

上界は、より弱い 2 つの理論でも成り立つ (Lean で検査済み。[upper-ja.md](upper-ja.md) の 7 節)。

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

ここで $`\mathsf{ATR}^3_0`$ は第三階の $`\mathsf{ATR}_0`$ ($`\Pi^2_0\text{-}\mathsf{CA}_0`$ に、クラスについて整礎な関係に沿った $`\Pi^2_0`$ 作用素の超限再帰を加えたもの) であり、$`T_{\mathrm{1Y}}`$ は $`\Pi^2_0\text{-}\mathsf{CA}_0`$ に、上界の証明が使う 2 つの再帰だけを加えたものである。

上端の述語の層を数詞で制限すると、$`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$ となる理論 $`T_{\lt\omega}`$ が得られる (Lean で検査した)。最初の $`\le`$ が真の不等号かどうかは分かっていない。$`T_{\lt\omega}`$ は、$`\Pi^2_0\text{-}\mathsf{CA}_0`$ に長さ $`\omega_1`$ 以下の再帰だけを加えた理論 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ ($`\mathsf{ACA}_0^+`$ の第三階での類似物) に含まれる。よって $`|\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$ である (Lean で検査した)。

## 方法

1. hzyhhzy は Lean で $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (高さ $`n+1`$ 以下の BMS の順序型) を証明した。Goucher は Lean で BMS 全体の順序数が $`|Z_2|`$ に等しいことを証明した。hzyhhzy はこれと合わせて $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$ を Lean で示している。
2. 本稿は**階段写像** $`\mathrm{St}_h`$ を定義する。これは高さ $`h`$ の BMS 行列 $`X`$ の前に $`h-1`$ 個の列 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$ を置き、各列に $`(h-1, h-2, \ldots, 0)`$ を足すものである。$`X`$ の展開 $`X[N]`$ は、$`\mathrm{St}_h(X)`$ からの BMS の展開の道で必ず得られる。
3. その道の上の行列はすべて、Phyrion の符号化 $`D`$ の像で、one-layer の 1-Y 数列に対応する。one-layer の数列では 1-Y の展開は 0-Y の展開に一致する。Phyrion は Lean で $`D(E^0_N(s)) = D(s)[N]`$ を証明している。よって $`\mathrm{seed}(h+1)`$ の下の BMS の降下は、1-Y の $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ の下の降下に移る。降下の長さについての帰納法で $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$ を得る。
4. $`\Pi^2_0\text{-}\mathsf{CA}_0`$ は $`\mathcal L_2`$ の文について $`Z_2`$ の保存拡大である (定義可能なクラスでモデルを拡張する)。

上界は次の手順による。

1. Phyrion は ZFC で 1-Y の整礎性を証明した (紙の証明)。強さを使うのは、$`L_{\omega_1}`$ 上の真理述語の塔とその上の Skolem 閉包から、可算順序数の列 $`\alpha_0 \lt \alpha_1 \lt \cdots`$ を作る段だけである。後半はその列の符号だけを読む。
2. 本稿は、この列の存在を表す $`\Sigma^1_2`$ 文 $`\mathsf S`$ をとり、$`\mathsf{ATR}_0 + \mathsf S`$ が 1-Y の整礎性を証明することを概略で示す。
3. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ は第三階の ATR (クラス上の超限再帰) を証明し、それで作る上端の述語と、名前 (項の値) の最初の隙間を使うと、選択公理なしに $`\mathsf S`$ を証明する。

下界の詳しい定義と証明は [lower.md](lower-ja.md)、上界の概略は [upper.md](upper-ja.md) にある。$`\Pi^2_0\text{-}\mathsf{CA}_0`$ の定義は [pi20-ca0-definition.md](pi20-ca0-definition-ja.md) にある。

## 何が証明済みか

| 部分 | 状態 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$、$`\sup = \lvert Z_2\rvert`$ | hzyhhzy と Goucher の Lean 証明 |
| 1-Y の整列性、正準再構成、$`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion の Lean 証明 |
| one-layer 補題、階段写像の補題、種の等式、組み立て、$`\Pi^2_0`$ の保存性 | 本稿の紙の証明 + 計算機検査 (Lean 未形式化) |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本稿の概略 (upper.md)。Lean で検査済み |
| $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本稿の概略 (upper.md の 7 節)。Lean で検査済み |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert`$ | 本稿の概略 (upper.md の 7 節)。Lean で検査済み |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | 本稿の概略 (upper.md の 7 節)。Lean で検査済み |

## 上界の Lean 証明の検証

Lean の主定理は `OneYBounds.upperBound : UpperBound` ([lean/OneYBounds/Main.lean](lean/OneYBounds/Main.lean)) である。`UpperBound` は「生成された 1-Y 数列の辞書式順序の整列性の証明 `wo` のどれについても `oneYType wo < pto₃ 1`」という命題である ([lean/OneYBounds/Statement.lean](lean/OneYBounds/Statement.lean))。これを次の 3 つの方法で確かめた。

1. **主定理の記述の監査.** 証明を書いたのとは別のエージェントに、記述に現れる定義を Goucher の z2_eq_bm4 と Mathlib まで追わせた。結果は次のとおりである。
   - `Presentation₃ k` は、数だけを量化する計算可能な順序の論理式と、その最小元原理の `theory₃ k` での導出の組である。これは Goucher の `Presentation` と欄ごとに同じ形である。`pto₃ k` はその順序型の上限で、Goucher の `z2Ordinal` と同じ形である。
   - `UpperBound` は空虚ではない。`wo` は命題の証明なので `oneYType wo` は `wo` によらず、証人 `Por.generated_strictWellOrder` がある。
   - 標準モデルでの健全性 (`fullModel₃_models`) により、各表示の順序は実際に整礎である。よって `pto₃ 1` が本来の値より大きくなることはない。
   - `theory₃ 1` の公理は [lower.md](lower-ja.md) の 1.4 節の定義と一致する。型 1 の内包公理の本体にも $`\Pi^2_1`$ を許しているが、クラスの内包公理から導けるので、本体を $`\Pi^2_0`$ に制限しても同じ理論になる (紙の議論)。
   - OneYBounds、1y-wo-por、z2_eq_bm4 のどこにも `sorry`、`axiom`、`opaque`、`native_decide` などはない。`#print axioms` は `propext`、`Classical.choice`、`Quot.sound` だけである。
   - 1y-wo-por の 1-Y の定義は、Phyrion の [1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) と一致する (差分は名前空間の改名と証明の修正だけ)。
2. **comparator.** [leanprover/comparator](https://github.com/leanprover/comparator) (Lean v4.33.0-rc1 用、landrun のサンドボックスつき) で検査した。
   - 課題のファイルは `OneYBounds.Statement` だけを import し、`OneYBounds.upperBound : UpperBound` と `Por.generated_strictWellOrder` を `sorry` で述べる。
   - 証明側は `OneYBounds.Main` である。許した公理は `propext`、`Quot.sound`、`Classical.choice` である。
   - 結果は「Lean default kernel accepts the solution」であった。
   - 対照として、文を `pto₃ 0` に変えた課題 (文の不一致で拒否された) と、`Classical.choice` を許さない設定 (公理違反で拒否された) も走らせた。
3. **expand の数値照合.** 1y-wo-por の `OneY.Numeric.expandValues` を Lean の実行ファイルにして、naruyoko の [YNySequence](https://naruyoko.github.io/YNySequence/) (Version 1 (+0.1.1)-a) の `expand` (script.js を Node.js で実行) と比べた。
   - 入力は種 $`(1,m)`$ から展開で得られる標準列とした。まず JS だけで次の 2 組 (計 171,000 件、重複を含む) を走らせた。
     - 種 $`(1,2), \dots, (1,8)`$ から 9 回以内の展開で得られる、値が 40 以下で長さが 14 以下の標準列 1,689 個と、$`N = 0,1,2,3`$ の組 6,756 件
     - 種 $`(1,2), \dots, (1,10)`$ から 40 回以内の展開で得られる、値が 10 以下で長さが 12 以下の標準列 27,374 個と、$`N = 0, \dots, 5`$ の組 164,244 件
   - この 171,000 件で一度でも実行される script.js の箇所を、V8 のカバレッジで調べた。次の 549 件は、それらの箇所をすべて実行する。
     - 値が 5 以下の列の 540 件
     - 値が 8 以下の列から選んだ 7 件
     - $`(1,3,6,8,11)`$ の $`N = 0`$ と $`(1,3,7,15)`$ の $`N = 1`$
   - 結果: 549 件すべてで Lean と JS の出力が一致した。
   - 実行時間 (Intel Core i7-14700F、WSL2): 549 件で、csimp で差し替えた Lean が 14 秒、JS が 0.02 秒だった。
   - `expand` の分岐のうち、171,000 件のどれでも実行されなかったものが 8 つある。そのうち 7 つは、コードからどの入力でも実行されないことが分かる (下の表の後に理由を書いた)。
   - Lean の側では、後続の場合と、bad root の層 $`K`$ について $`k \lt K`$、$`k = K`$、$`k \gt K`$ の 3 つの層の作り方をすべて通った。
   - **計算の高速化.** `expandValues` は、層と山の行を、値を保存しない関数として持つ。そのため、層の数 (列の最大値) が 1 増えるごとに計算時間が約 3 倍になる ($`(1,2,4,8,9)`$ の $`N = 0`$ は 170 秒で終わらない)。
     - 照合では、`rows` と `layers` を、列 $`0, \dots, c`$ を表にして計算する版 `rowsFast`、`layersFast` に差し替えた。
     - 差し替えには `@[csimp]` を使った。これはコンパイルしたコードだけを替える仕組みで、元の定義と等しいという定理 `rows_eq_rowsFast`、`layers_eq_layersFast` を Lean で証明してある。定義と証明は変えていない。
     - 差し替えはこの照合のための作業用のコピーだけで行い、1y-wo-por には入れていない。
     - 差し替えた版の出力は、差し替えない版で計算した 547 件 (値が 8 以下) とバイト単位で同じだった。

### 数値照合の分岐と件数

script.js の `expand` の分岐ごとに、その分岐の中の文を実行したケースの数を数えた。

| script.js の分岐 | 行 | 照合した 549 件 |
|---|---:|---:|
| 後続 (末尾に親がない) | 181 | 140 |
| 極限 (末尾に親がある) | 183 | 409 |
| 極限 › 山崩し (対角線の末尾が 1) | 193 | 409 |
| 極限 › 噴火 (対角線を再帰的に展開) | 203 | 16 |
| 極限 › 親を固定した要素の受け渡し (v 記法) | 141 | 1 |
| 写しを作る (N ≥ 1) | 227 | 307 |
| 写し › 昇順 | 257 | 307 |
| 昇順 › Bb | 260 | 5 |
| 昇順 › Bb › bad root の列 | 263 | 5 |
| 昇順 › Bb › その他の列 | 265 | 2 |
| ⛔️ 昇順 › Bb › 親が見つからない | 273 | 0 |
| 昇順 › Br replace | 281 | 307 |
| 昇順 › Br replace › 噴火のときの bad root の列 | 284 | 12 |
| 昇順 › Br replace › その他の列 | 286 | 307 |
| 昇順 › Br replace › 親が見つからない | 294 | 158 |
| 昇順 › Br extend | 302 | 12 |
| 昇順 › Br extend › 噴火のときの bad root の列 | 305 | 12 |
| ⛔️ 昇順 › Br extend › その他の列 | 307 | 0 |
| 昇順 › Br extend › 親が見つからない | 315 | 12 |
| 昇順 › Be | 324 | 259 |
| ⛔️ 昇順 › Be › 噴火のときの bad root の列 | 327 | 0 |
| 昇順 › Be › その他の列 | 329 | 259 |
| 昇順 › Be › 親が見つからない | 337 | 259 |
| 写し › 昇順でない | 348 | 2 |
| ⛔️ 昇順でない › bad root の列の警告 | 347 | 0 |
| ⛔️ 昇順でない › 新しい段を足す | 349 | 0 |
| ⛔️ 昇順でない › bad root の列 | 355 | 0 |
| 昇順でない › その他の列 | 357 | 2 |
| 昇順でない › 親が見つからない | 365 | 2 |
| 昇順の判定で bad root の段の該当位置が空 | 244 | 0 |
| 山から数列への復元 › 値が既にある | 385 | 545 |
| 山から数列への復元 › 左上と親から計算 | 386 | 271 |
| ⛔️ 例外「Mountain not complete」 | 388 | 0 |

- 件数は、その分岐の中の文を一度でも実行したケースの数である。再帰呼び出しの中で実行した場合も数える。V8 のカバレッジで測った。
- 噴火のケースは、対角線を再帰的に展開する中で山崩しも実行する。そのため山崩しの件数は極限の件数と同じになる。一番外側の呼び出しで山崩しになるのは、549 件のうち 393 件である。
- Bb、Br replace、Br extend、Be は script.js のコメントにある名前である。
- 件数が 0 の 8 つの分岐は、171,000 件のどれでも実行されなかった。そのうち ⛔️ を付けた 7 つは、次の理由でどの入力でも実行されない。これは script.js を読んだ議論で、機械では検査していない。
  - Br extend › その他の列 (307 行): Br extend に入るのは bad root の列だけで、その中の else に入るのは山崩しのときだけである。山崩しでは `cutHeight` と `badRootHeight` が等しいので、Br extend の行の範囲が空になる。
  - Be › 噴火のときの bad root の列 (327 行): 噴火では `badRootHeight` が bad root の列の最上段なので、bad root の列では Be の行の範囲が空になる。
  - 昇順でない › bad root の列の警告 (347 行)、昇順でない › bad root の列 (355 行): bad root の段は bad root の列を含むので、bad root の列では昇順の判定が最初の一歩で真になる。
  - 昇順でない › 新しい段を足す (349 行): 行の番号は `seamHeight` 未満で、`seamHeight` は切った後の段の数以下なので、その段は既にある。
  - Bb › 親が見つからない (273 行): 写す要素の親は、元の列か、同じ回 (bad root の列では一つ前の回) に写した列にある。その列には同じ段の要素が既にある。
  - 例外「Mountain not complete」(388 行): 写した列の各段の上には次の段が作られる。各列の写しの最上段は元の列の最上段から写すので、親を持たない。
- 残りの「昇順の判定で bad root の段の該当位置が空」(244 行) は、bad root の列と切った列の間の列が bad root の段に必ずあるか、という山の性質による。コードだけでは決まらず、確かめていない。

Lean の側の場合分けと件数は次のとおりである。一番外側の呼び出しで山崩しになるケースは、極限の 409 件すべてで、Lean で bad root の層が $`K = 0`$ になるケースと一致した (噴火は $`K \ge 1`$ に当たる)。

| Lean の場合分け | 照合した 549 件 |
|---|---:|
| 後続 (bad root がない) | 140 |
| bad root の層 $`K = 0`$ | 393 |
| bad root の層 $`K \ge 1`$ ($`k \lt K`$ の層がある) | 16 |
| $`k \gt K`$ の層がある | 409 |
| bad root の行 $`d = 0`$ | 402 |
| bad root の行 $`d \ge 1`$ | 7 |

## 計算機検査

Node.js だけで動く。外部パッケージは使わない。

```sh
sh tools/run-all.sh                 # 既定の範囲で全検査を実行
node tools/check-simulation.js 1 3 8 3   # h=1..3, 8 列以下, 展開の引数 3 以下
node tools/check-engine.js PATH/TO/engine.js 6 7 3   # Phyrion の y1/engine.js との照合
```

| スクリプト | 検査する主張 |
|---|---|
| `tools/check-engine.js` | 本稿の 1-Y 実装と [Phyrion の y1/engine.js](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/y1/engine.js) の一致 |
| `tools/check-onelayer.js` | one-layer 数列で 1-Y の展開 = 0-Y の展開、one-layer が展開で保たれる |
| `tools/check-onelayer-desc.js` | $`(1,2,\ldots,2^m)`$ の子孫で同じ主張 |
| `tools/check-seeds.js` | $`(1,3)[m] = (1,2,\ldots,2^m)`$、$`D(1,2,\ldots,2^m) = R_m`$、$`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$ |
| `tools/check-stair-any.js` | 階段写像の補題 (任意の行列で) |
| `tools/check-simulation.js` | 生成行列 $`X`$ ごとに、$`\mathrm{St}_h(X)`$ から $`\mathrm{St}_h(X[N])`$ への道と、その各段の 1-Y への移送 |

結果は `results/` にある。すべて失敗 0 である。範囲は [lower.md の 6 節](lower-ja.md#6-計算機検査) にある。

## ファイル

- `lower.md`: 下界の定義、定理、証明、検査の範囲
- `upper.md`: 上界の証明の概略
- `docs/plan.md`: 上界を Lean で形式化する計画
- `docs/task.md`: 進捗ツリー
- `map.html`: PrSS から WBM までの定義日と強さの図。公開版は [koteitan.github.io/1y-bounds/map.html?lang=ja](https://koteitan.github.io/1y-bounds/map.html?lang=ja)
- `tools/bms.js`: BM4 (Goucher の参照定義に合わせた実装)
- `tools/oney.js`: 1-Y 数列 (Phyrion の定義の独立実装)
- `tools/zeroy.js`: 0-Y の符号化 $`D`$ と復号 $`F`$
- `tools/staircase.js`: 階段写像 $`\mathrm{St}_h`$ と $`R_m`$
- `tools/check-*.js`: 検査
- `results/`: 検査の出力

## 参考文献

- hzyhhzy, *proof-theoretic-ordinal-results*: <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
- A. P. Goucher, *z2_eq_bm4*: <https://github.com/apgoucher/z2_eq_bm4>
- Phyrion, *1Y-Well-Ordering-Lean* (1-Y の定義・整列性の Lean 証明・0-Y と BMS の同型): <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
- Phyrion, 1-Y の整礎性の ZFC での証明: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
- koteitan, *1y-wo-por* (1-Y の山の定義の解説): <https://github.com/koteitan/1y-wo-por>
- R. Hunter: <https://arxiv.org/abs/2307.04606>
- MathOverflow 518288: <https://mathoverflow.net/q/518288>
