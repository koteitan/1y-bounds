[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 数列の順序数の上下界

1-Y 数列の順序数は、次の二つの理論の証明論的順序数の間にある。

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|
\lt |\text{1-Y}|
\lt |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

ここで $`|\text{1-Y}|`$ は、1-Y の規則で生成した標準列を辞書式順序で並べたときの順序型である。
したがって、$`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たす自然数は
**$`k=0`$ だけ**である。$`k \ge 1`$ の場合は、上の不等式と[証明論的順序数の単調性](lean/OneYBounds/Ordinal3.lean#L79)から従う。

## 主定理

| 結果 | 主張 | 証明 | 証明完了の記録（JST） |
|---|---|---|---|
| 1-Y の下界 | $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert \lt \lvert\text{1-Y}\rvert`$ | [定理 A の系と定理 B](lower-ja.md#2-主結果)（紙の証明） | [2026-12-13 14:08:21](https://github.com/koteitan/1y-bounds/commit/0afbfdbb5ec3c7605b6776daae500e0344c0f46d) |
| 1-Y の上界 | $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17) | [2026-12-13 23:03:48](https://github.com/koteitan/1y-bounds/commit/09dc27ab862f5fc7d40d207c553cc18901a750f1) |
| 2 つの再帰による上界 | $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ | [`Weak.oneY_lt_pto1Y`](lean/OneYBounds/Weak.lean#L377) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 層数を制限した上界 | $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert`$ | [`Weak.oneY_le_ptoOmega`](lean/OneYBounds/Weak.lean#L398) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 再帰の長さを制限した上界 | $`\lvert\text{1-Y}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ | [`Plus.oneY_le_ptoPlus`](lean/OneYBounds/Plus.lean#L364) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |

日時は、完成した証明を初めて収録したコミットの時刻（日本時間）である。
その時点までに証明が完成していたことを示す。最後の 3 件は同じコミットに収録された。

表の上界はすべて [Lean](lean/OneYBounds.lean) で証明した。表の `Weak` と `Plus` は `OneYBounds` 内の名前空間である。
最後の 2 行の不等式が狭義かどうかは、この証明からは分からない。

### 上界に使う理論の関係

[基礎理論](pi20-ca0-definition-ja.md) $`\Pi^2_0\text{-}\mathsf{CA}_0`$ にどの超限再帰を加えるかで、上界を細かく比較できる。
$`\mathsf{ATR}^3_0`$ は第三階の超限再帰を許し、$`T_{\mathrm{1Y}}`$ は 1-Y の上界の証明に使う 2 つの再帰だけを許す。
$`T_{\lt\omega}`$ はそのうち上端の述語の層数に有限の上限を設け、各上限について公理を置く。
$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ は再帰の長さを $`\omega_1`$ 以下に制限する。定義は [上界の証明の第 7 節](upper-ja.md) にある。

| 順序数の比較 | Lean の定理（左から順に） |
|---|---|
| $`\lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Weak.ptoOmega_le_pto1Y`](lean/OneYBounds/Weak.lean#L408)、[`Weak.pto1Y_le_ptoATR`](lean/OneYBounds/Weak.lean#L416) |
| $`\lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Plus.ptoOmega_le_ptoPlus`](lean/OneYBounds/Plus.lean#L344)、[`Plus.ptoPlus_le_ptoATR`](lean/OneYBounds/Plus.lean#L353) |
| $`\lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`Weak.ptoATR_le_pto₃`](lean/OneYBounds/Weak.lean#L427) |

### 他の順序数表記との比較

$`|Z_2| \lt |\text{1-Y}|`$ は、次の外部の Lean 証明を組み合わせても得られる。$`\operatorname{otp}`$ は順序型を表す。

| 主張 | 外部の Lean 証明 |
|---|---|
| $`\lvert Z_2\rvert = \operatorname{otp}(\mathrm{BM4})`$ | Goucher [`Z2BM4.z2_eq_bm4`](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46) |
| $`\operatorname{otp}(\mathrm{BM4}) \lt \operatorname{otp}(\mathrm{TBMS}) \lt \lvert\text{1-Y}\rvert \lt \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}})`$ | Phyrion1343 [`OrdinalPTO.comparison`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OrdinalPTO.lean#L33) |

Phyrion1343 はさらに、1-Y の順序型を算術の理論の証明論的順序数として求めた。
[`oneY_pto`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OneYTruth/ACA.lean#L22) の第 1 の等式は、層 $`r`$ の根で添字づけた反射公理を $`F_r`$ と書くと次のようになる。

```math
|\text{1-Y}| = \left|\mathsf{ACA}_0 + \{F_r \mid r \ge 1\}\right|_{\mathrm{WO}}.
```

このリポジトリの [`wy-pto/`](wy-pto/README-ja.md) では、上の表にある weak-magma ω-Y と公式の ω-Y を比較した。

| 結果 | Lean の定理 |
|---|---|
| 公式と weak-magma の順序型が等しい | [`WyPto.omegaType_eq_weak`](wy-pto/WyPto/Transfer/Cofinality.lean#L46) |
| weak-magma から公式への共終な順序埋め込みがある | [`WyPto.weakEmbedding_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L35) |
| 両者の種の順位の族は互いに共終である | [`WyPto.seeds_mutually_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L49) |
| 公式の順序型は $`\mathsf{ACA}_0`$ にすべての有限の鍵長に対する有限帯の反射公理を加えた理論の WO-PTO に等しい | [`WyPto.omegaType_eq_woPTO`](wy-pto/WyPto/Transfer/Cofinality.lean#L64) |

## 1-Y の下界の証明

標準列 $`s`$ の順位を $`o(s)`$ とする。[階段写像を使った紙の証明](lower-ja.md#2-主結果)では、各自然数 $`n`$ について次の評価を得る。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,2,4,\ldots,2^{n+2})) \lt o((1,3)),
\qquad |Z_2| \le o((1,3)) \lt |\text{1-Y}|.
```

この証明のうち、階段写像による移送と保存性の議論は Lean では未形式化である。展開と階段写像の補題は[有限の範囲で計算機検査](#計算機検査)も行った。

1. hzyhhzy は Lean で $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (高さ $`n+1`$ 以下の BMS の順序型) を証明した。Goucher は Lean で BMS 全体の順序数が $`|Z_2|`$ に等しいことを証明した。hzyhhzy はこれと合わせて $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$ を Lean で示している。
2. 本稿は**階段写像** $`\mathrm{St}_h`$ を定義する。これは高さ $`h`$ の BMS 行列 $`X`$ の前に $`h-1`$ 個の列 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$ を置き、各列に $`(h-1, h-2, \ldots, 0)`$ を足すものである。$`X`$ の展開 $`X[N]`$ の像 $`\mathrm{St}_h(X[N])`$ は、$`\mathrm{St}_h(X)`$ からの BMS の展開の道で必ず得られる。
3. その道の上の行列はすべて、Phyrion の符号化 $`D`$ の像で、one-layer の 1-Y 数列に対応する。one-layer の数列では 1-Y の展開は 0-Y の展開に一致する。Phyrion は Lean で $`D(E^0_N(s)) = D(s)[N]`$ を証明している。よって $`\mathrm{seed}(h+1)`$ の下の BMS の降下は、1-Y の $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ の下の降下に移る。降下の長さについての帰納法で $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$ を得る。
4. $`\Pi^2_0\text{-}\mathsf{CA}_0`$ は $`\mathcal L_2`$ の文について $`Z_2`$ の保存拡大である (定義可能なクラスでモデルを拡張する)。

## 1-Y の上界の証明

[上界の証明](upper-ja.md)では、1-Y の山の図式と展開の証書を並べた木を作り、その Kleene–Brouwer 順序を自然数上の順序 $`P`$ として表す。

```math
|\text{1-Y}| \lt \operatorname{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

1. 空でない列への展開を木の子への移動に対応させ、[`Child.lt_type`](lean/OneYBounds/Child.lean#L78) で左の不等式を示す。
2. [`Supplied.lemmaC`](lean/OneYBounds/LemmaC.lean#L478) と [`LemmaA.minimumPrinciple_true`](lean/OneYBounds/LemmaA.lean#L33) により、$`\Pi^2_1\text{-}\mathsf{CA}_0`$ のすべてのモデルで $`P`$ の最小元原理が成り立つ。[`Final.presentation`](lean/OneYBounds/Final.lean#L29) で完全性定理から導出を得て、右の不等式を示す。

## 1-Y の上界の Lean 証明の検証

1-Y の上界の主定理は [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17) である。`UpperBound` は「生成された 1-Y 数列の辞書式順序の整列性の証明 `wo` のどれについても `oneYType wo < pto₃ 1`」という命題である ([命題の定義](lean/OneYBounds/Statement.lean#L30))。これを次の 3 つの方法で確かめた。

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
3. **expand の数値照合.** 1y-wo-por の [`OneY.Numeric.expandValues`](https://github.com/koteitan/1y-wo-por/blob/e3bf087c937ec02171b761cf9cdf4f73e92b4e62/OneY/Expansion.lean#L51) を Lean の実行ファイルにして、naruyoko の [YNySequence](https://naruyoko.github.io/YNySequence/) (Version 1 (+0.1.1)-a) の `expand` (script.js を Node.js で実行) と比べた。**初回の 549 件と追加の 4,000 件の計 4,549 件すべてで、Lean と JS の出力が一致した。**
   - **初回の照合**では、種 $`(1,m)`$ から展開で得られる標準列を入力とした。まず JS だけで次の 2 組 (計 171,000 件、重複を含む) を走らせた。
     - 種 $`(1,2), \dots, (1,8)`$ から 9 回以内の展開で得られる、値が 40 以下で長さが 14 以下の標準列 1,689 個と、$`N = 0,1,2,3`$ の組 6,756 件
     - 種 $`(1,2), \dots, (1,10)`$ から 40 回以内の展開で得られる、値が 10 以下で長さが 12 以下の標準列 27,374 個と、$`N = 0, \dots, 5`$ の組 164,244 件
   - この 171,000 件で一度でも実行される script.js の箇所を、V8 のカバレッジで調べた。次の 549 件は、それらの箇所をすべて実行する。
     - 値が 5 以下の列の 540 件
     - 値が 8 以下の列から選んだ 7 件
     - $`(1,3,6,8,11)`$ の $`N = 0`$ と $`(1,3,7,15)`$ の $`N = 1`$
   - 初回の 549 件にかかった時間は、`@[csimp]` で高速化した Lean が 14 秒、JS が 0.02 秒だった (Intel Core i7-14700F、WSL2)。
   - **追加の照合**では、初回の探索で一度も通らなかった [`script.js` の 244 行](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js#L227-L245) に入る標準列を探した。種 $`(1,3),(1,4),(1,5)`$ から、途中の列も含めて値が 64 以下、長さが 12 以下、展開が 32 回以内という条件で幅優先に探索した。
     - $`N = 1`$ で 244 行に入る異なる標準列を見つけた順に 1,000 個選び、それぞれ $`N = 0,1,2,3`$ で照合した。分岐の件数は元の `script.js` を変更せずに V8 で測った。
     - [Yukito 版の Lean 実装](https://github.com/koteitan/1y-expand-equiv/blob/272302f203389abadd98137c12f0de487075febc/Equiv/Yukito.lean#L578) でも種からの生成経路をすべて再現し、4,000 件の出力が JS と一致することを確認した。
   - Lean の側では、後続の場合と、bad root の層 $`K`$ について $`k \lt K`$、$`k = K`$、$`k \gt K`$ の 3 つの層の作り方をすべて通った。
   - **計算の高速化.** `expandValues` は、層と山の行を、値を保存しない関数として持つ。そのため、層の数 (列の最大値) が 1 増えるごとに計算時間が約 3 倍になる ($`(1,2,4,8,9)`$ の $`N = 0`$ は 170 秒で終わらない)。
     - 照合では、`rows` と `layers` を、列 $`0, \dots, c`$ を表にして計算する版 `rowsFast`、`layersFast` に差し替えた。
     - 差し替えには `@[csimp]` を使った。これはコンパイルしたコードだけを替える仕組みで、元の定義と等しいという定理 `rows_eq_rowsFast`、`layers_eq_layersFast` を Lean で証明してある。定義と証明は変えていない。
     - 差し替えはこの照合のための作業用のコピーだけで行い、1y-wo-por には入れていない。
     - 初回の 547 件 (値が 8 以下) は差し替えない版でも計算し、差し替えた版と出力がバイト単位で一致することを確認した。

### 数値照合の分岐と件数

**⛔️ を付けた 7 分岐を除き、表の各分岐を 10 件以上で確認した。** 追加の照合だけで、v 記法を通る異なる標準列を 145 個確認した。

標準列と展開番号 $`N`$ の組を 1 件とする。再帰呼び出しを含めて、同じ組で同じ分岐を何度通っても 1 件と数える。

| script.js の分岐 | 行 | 件数 (全 4,549 件) |
|---|---:|---:|
| 後続 (末尾に親がない) | 181 | 140 |
| 極限 (末尾に親がある) | 183 | 4,409 |
| 極限 › 山崩し (対角線の末尾が 1) | 193 | 4,409 |
| 極限 › 噴火 (対角線を再帰的に展開) | 203 | 580 |
| 極限 › 親を固定した要素の受け渡し (v 記法) | 141 | 581 |
| 写しを作る (N ≥ 1) | 227 | 3,307 |
| 写し › 昇順 | 257 | 3,307 |
| 昇順 › Bb | 260 | 3,005 |
| 昇順 › Bb › bad root の列 | 263 | 3,005 |
| 昇順 › Bb › その他の列 | 265 | 3,002 |
| ⛔️ 昇順 › Bb › 親が見つからない | 273 | 0 |
| 昇順 › Br replace | 281 | 3,307 |
| 昇順 › Br replace › 噴火のときの bad root の列 | 284 | 435 |
| 昇順 › Br replace › その他の列 | 286 | 3,307 |
| 昇順 › Br replace › 親が見つからない | 294 | 3,155 |
| 昇順 › Br extend | 302 | 435 |
| 昇順 › Br extend › 噴火のときの bad root の列 | 305 | 435 |
| ⛔️ 昇順 › Br extend › その他の列 | 307 | 0 |
| 昇順 › Br extend › 親が見つからない | 315 | 435 |
| 昇順 › Be | 324 | 3,259 |
| ⛔️ 昇順 › Be › 噴火のときの bad root の列 | 327 | 0 |
| 昇順 › Be › その他の列 | 329 | 3,259 |
| 昇順 › Be › 親が見つからない | 337 | 3,259 |
| 写し › 昇順でない | 348 | 3,002 |
| ⛔️ 昇順でない › bad root の列の警告 | 347 | 0 |
| ⛔️ 昇順でない › 新しい段を足す | 349 | 0 |
| ⛔️ 昇順でない › bad root の列 | 355 | 0 |
| 昇順でない › その他の列 | 357 | 3,002 |
| 昇順でない › 親が見つからない | 365 | 3,002 |
| 昇順の判定で bad root の段の該当位置が空 | 244 | 3,000 |
| 山から数列への復元 › 値が既にある | 385 | 4,545 |
| 山から数列への復元 › 左上と親から計算 | 386 | 3,271 |
| ⛔️ 例外「Mountain not complete」 | 388 | 0 |

- 噴火のときも、対角線を再帰的に展開する中で山崩しを実行する。そのため山崩しの件数は極限の件数と同じになる。
- Bb、Br replace、Br extend、Be は `script.js` のコメントにある名前である。

#### 244 行に入る例

**bad root の列と切った列の間には、bad root の段に達しない列があることが分かった。** 追加の 1,000 個のうち、958 個は一番外側の呼び出しで、42 個は対角線を展開する再帰呼び出しの中だけで 244 行に入った。写しを作らない $`N = 0`$ ではこの判定を行わないので、表の件数は 3,000 件になる。

例えば、種 $`(1,3)`$ に展開番号 `4,1,1,1,0,1,1,0,1,0,1,0,1,1,1,0` を順に適用すると、標準列 $`(1,2,4,8,9,8)`$ が得られる。列と段を 0 から数え、空の位置を `.` で表すと、山は次のようになる。

```text
列番号   0  1  2  3  4  5
第3段    .  .  .  1  .  1
第2段    .  .  1  2  .  2
第1段    .  1  2  4  1  4
第0段    1  2  4  8  9  8
```

bad root は第 2 段の列 2 にあり、切るのは列 5 である。第 2 段にある列は 2、3、5 だけなので、列 4 の判定で 244 行の `isAscending=false` を実行する。$`N = 1`$ で展開すると $`(1,2,4,8,9,7,12,13)`$ になる。

#### 0 件だった分岐

⛔️ を付けた 7 分岐が実行されない理由を以下に示す。これは `script.js` を読んだ議論で、機械では検査していない。

- Br extend › その他の列 (307 行)。Br extend に入るのは bad root の列だけで、その中の else に入るのは山崩しのときだけである。山崩しでは `cutHeight` と `badRootHeight` が等しいので、Br extend の行の範囲が空になる。
- Be › 噴火のときの bad root の列 (327 行)。噴火では `badRootHeight` が bad root の列の最上段なので、bad root の列では Be の行の範囲が空になる。
- 昇順でない › bad root の列の警告 (347 行)、昇順でない › bad root の列 (355 行)。bad root の段は bad root の列を含むので、bad root の列では昇順の判定が最初の一歩で真になる。
- 昇順でない › 新しい段を足す (349 行)。行の番号は `seamHeight` 未満で、`seamHeight` は切った後の段の数以下なので、その段は既にある。
- Bb › 親が見つからない (273 行)。写す要素の親は、元の列か、同じ回 (bad root の列では一つ前の回) に写した列にある。その列には同じ段の要素が既にある。
- 例外「Mountain not complete」(388 行)。写した列の各段の上には次の段が作られる。各列の写しの最上段は元の列の最上段から写すので、親を持たない。

#### Lean の場合分け

極限の 4,409 件すべてで、一番外側の呼び出しが山崩しなら $`K = 0`$、噴火なら $`K \ge 1`$ だった。

| Lean の場合分け | 件数 (全 4,549 件) |
|---|---:|
| 後続 (bad root がない) | 140 |
| bad root の層 $`K = 0`$ | 3,829 |
| bad root の層 $`K \ge 1`$ ($`k \lt K`$ の層がある) | 580 |
| $`k \gt K`$ の層がある | 4,409 |
| bad root の行 $`d = 0`$ | 954 |
| bad root の行 $`d \ge 1`$ | 3,455 |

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

- [lean/OneYBounds.lean](lean/OneYBounds.lean) は 1-Y の上界の Lean 証明を読み込み、各定理の依存公理を表示する。
- [lower-ja.md](lower-ja.md) に下界の証明と検査の範囲、[upper-ja.md](upper-ja.md) に上界の証明の解説がある。
- [wy-pto/README-ja.md](wy-pto/README-ja.md) に ω-Y の主定理とビルド手順がある。
- [形式化の計画](docs/plan-ja.md) と [進捗の記録](docs/task-ja.md) に 1-Y の証明の各段階をまとめた。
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
