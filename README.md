# 1-Y 数列の順序数の上下界: $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$？

## 問い

1-Y 数列 (Y 数列) の順序数 $`|\text{1-Y}|`$ について、$`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ となる $`k`$ を、
[hzyhhzy/proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) と同じ方法
(BMS の行数を介して証明論的順序数を測る方法) で求める。
また、$`|\text{1-Y}| \lt |\Pi^x_y\text{-}\mathsf{CA}_0|`$ となる上界を求める。

## 答（未検証）

$`k = 0`$ である。

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o\bigl((1,2,4,\ldots,2^{n+2})\bigr) < o((1,3)),\qquad |\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| .
```

ここで $`o(s)`$ は 1-Y の標準列 $`s`$ の順序数、$`|\text{1-Y}|`$ は標準列全体の辞書式順序の順序型である。

上界は $`x = 2`$, $`y = 1`$ である (Lean で検査済み。ただし展開の整礎性 (1y-wo-por で Lean 証明済み) は、まだ import せず仮定に取っている)。

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

よって、この概略が正しければ $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ を満たすのは $`k = 0`$ だけで、1-Y の順序数は $`\Pi^2_0\text{-}\mathsf{CA}_0`$ と $`\Pi^2_1\text{-}\mathsf{CA}_0`$ の証明論的順序数の間にある。この間は広い (一つ下の型では $`\mathsf{ACA}_0`$ と $`\Pi^1_1\text{-}\mathsf{CA}_0`$ の間、BMS では 2 行の行列全体に当たる)。詳しくは [upper.md](upper.md) の 7 節にある。
利用者が $`\Pi^1_k`$ のつもりで書いた場合は、すべての $`k`$ で $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$ が成り立つ。

## 方法

1. hzyhhzy は Lean で $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (高さ $`n+1`$ 以下の BMS の順序型) を証明した。Goucher は Lean で BMS 全体の順序数が $`|Z_2|`$ に等しいことを証明した。hzyhhzy はこれと合わせて $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$ を Lean で示している。
2. 本稿は**階段写像** $`\mathrm{St}_h`$ を定義する。これは高さ $`h`$ の BMS 行列 $`X`$ の前に $`h-1`$ 個の列 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$ を置き、各列に $`(h-1, h-2, \ldots, 0)`$ を足すものである。$`X`$ の展開 $`X[N]`$ は、$`\mathrm{St}_h(X)`$ からの BMS の展開の道で必ず得られる。
3. その道の上の行列はすべて、Phyrion の符号化 $`D`$ の像で、one-layer の 1-Y 数列に対応する。one-layer の数列では 1-Y の展開は 0-Y の展開に一致する。Phyrion は Lean で $`D(E^0_N(s)) = D(s)[N]`$ を証明している。よって $`\mathrm{seed}(h+1)`$ の下の BMS の降下は、1-Y の $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ の下の降下に移る。降下の長さについての帰納法で $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$ を得る。
4. $`\Pi^2_0\text{-}\mathsf{CA}_0`$ は $`\mathcal L_2`$ の文について $`Z_2`$ の保存拡大である (定義可能なクラスでモデルを拡張する)。

上界は次の手順による。

1. Phyrion は ZFC で 1-Y の整礎性を証明した (紙の証明)。強さを使うのは、$`L_{\omega_1}`$ 上の真理述語の塔とその上の Skolem 閉包から、可算順序数の列 $`\alpha_0 \lt \alpha_1 \lt \cdots`$ を作る段だけである。後半はその列の符号だけを読む。
2. 本稿は、この列の存在を表す $`\Sigma^1_2`$ 文 $`\mathsf S`$ をとり、$`\mathsf{ATR}_0 + \mathsf S`$ が 1-Y の整礎性を証明することを概略で示す。
3. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ は第三階の ATR (クラス上の超限再帰) を証明し、それで作る上端の述語と、名前 (項の値) の最初の隙間を使うと、選択公理なしに $`\mathsf S`$ を証明する。

下界の詳しい定義と証明は [lower.md](lower.md)、上界の概略は [upper.md](upper.md) にある。

## 何が証明済みか

| 部分 | 状態 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$、$`\sup = \lvert Z_2\rvert`$ | hzyhhzy と Goucher の Lean 証明 |
| 1-Y の整列性、正準再構成、$`F(D(s)) = s`$、$`D(E^0_N(s)) = D(s)[N]`$ | Phyrion の Lean 証明 |
| one-layer 補題、階段写像の補題、種の等式、組み立て、$`\Pi^2_0`$ の保存性 | 本稿の紙の証明 + 計算機検査 (Lean 未形式化) |
| 上界 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 本稿の概略 (upper.md)。Lean で検査済み。ただし展開の整礎性 (1y-wo-por で Lean 証明済み) は、まだ import せず仮定に取っている |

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

結果は `results/` にある。すべて失敗 0 である。範囲は [lower.md の 6 節](lower.md#6-計算機検査) にある。

## ファイル

- `lower.md`: 下界の定義、定理、証明、検査の範囲
- `upper.md`: 上界の証明の概略
- `docs/plan.md`: 上界を Lean で形式化する計画
- `docs/task.md`: 進捗ツリー
- `map.html`: PrSS から WBM までの定義日と強さの図。公開版は [koteitan.github.io/1y-bounds/map.html](https://koteitan.github.io/1y-bounds/map.html)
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
