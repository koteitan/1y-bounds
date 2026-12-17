# 公式の ω-Y の WO-PTO：予想と計画

調べた日は 2026-12-14 である。

## 0. 記号

- 種 $`S_D = (1, D+2)`$（$`D \ge 1`$）。鍵の長さは $`K = D - 1`$ である。
- $`b(D)`$：weak-magma ω-Y で、$`S_D`$ の真の子孫を辞書式の順序で並べた順序型（WO-PTO-Lean の `b D`）。
- $`a(D)`$：公式の ω-Y で同じものを作った順序型。
- $`\mu(K, r)`$：鍵の長さ $`K`$、帯 $`r`$ 本の有限帯の模型（`Bands K r X`）を持つ可算な整列順序の型の最小値。$`\mathrm{scale}(K) = \sup_r \mu(K, r+1)`$。
- $`T_D`$：$`\mathrm{ACA}_0`$ に、鍵の長さ $`D-1`$ の有限帯の反映の公理 $`F_r`$（$`r \ge 1`$）を足した理論。

WO-PTO-Lean（[Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)）が証明したこと：

- $`|T_{K+1}|_{\mathrm{WO}} = \mathrm{scale}(K)`$（`reflection_exact`。ω-Y に依らない）。
- $`b(K+1) \le \mathrm{scale}(K)`$（`b_le_scale`、静的な上界。weak の展開の補題を使う）。
- $`\mathrm{scale}(K) \le b(K+1)`$（`Seven` の模擬。weak の展開の補題を使う）。

## 1. 予想

```math
a(D) = b(D) = |T_D|_{\mathrm{WO}} \quad (D \ge 1), \qquad
\mathrm{otp}(\omega\text{-Y}_{\mathrm{official}}) = \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}}) = \Bigl|\bigcup_D T_D\Bigr|_{\mathrm{WO}}.
```

公式の標準形は weak の標準形より真に多い（§3）。それでも順序型は同じ、という予想である。

## 2. 上界 $`a(D) \le \mathrm{scale}(D-1)`$ の道

WO-PTO-Lean の静的な上界（`StaticRank`、`StaticSplice`、`StaticOrigin` など）は、実の辺を原子にして、有限帯の模型で山を読む。展開のたびに、新しい山の原子を古い山の原子に分類する（基、予備、継ぎ目）。帯は行の $`\omega^K`$ の係数、鍵は尺度 $`K-1, \ldots, 0`$ の型板である。

公式の展開では実の辺の分類が破れる（wy-wo-por の notes/01、notes/04 と同じ最小の例 $`(1,3,3)[2]`$）。wy-wo-por が使った脚の原子に替えると、有限帯の分類が数値では成り立つ。

| 原子の系 | 標本 | 展開の回数 | 失敗 |
|---|---|---:|---:|
| 実の辺 | $`K = 1`$、幅優先 400 個 | 1128 | 26 |
| 実の辺 + 脚 | $`K = 1, 2, 3`$、幅優先 2500 個ずつ | 21894 | 0 |
| 実の辺 + 脚 | 標準形の標本 s1〜s3、$`K = s_1 - 2`$ と $`K+1`$ | 81054 | 0 |
| 実の辺 + 脚 | $`K = 1, 2, 3`$、種からの乱歩 | 35382 | 0 |
| 脚だけ（wy-wo-por の Lean の系） | $`K = 1, 2, 3`$、種からの乱歩 | 35382 | 0 |

- 試験：[tools/band-reserve.cjs](../tools/band-reserve.cjs)。公式の展開は wy-wo-por の reference/official/omegay.cjs。
- 制御は末列の一番上の節点の脚の原子。継ぎ目は「同じ帯、鍵は写した鍵以下、元の原子は制御より（帯、鍵）の辞書式で前」で判定した（`Bands.reflect` の形）。
- 最初の子 $`S_{K+1}[n]`$ の山の帯は $`n`$ 以下で、weak の上界 $`n + 2`$ 未満に入る。

分類がすべての展開で成り立てば、WO-PTO-Lean の議論はそのまま通り、$`a(K+1) \le \mathrm{scale}(K)`$ が出る見込みである。

### 2.1 弱い上界 $`a(D) \le b(D+1)`$ の近道

帯の一致を証明し直すのは、wy-wo-por の分類の証明（約 10 万行）に帯の情報を足す仕事になる。そこで、帯を 1 本にして、$`\omega_1`$ 版の鍵（尺度 $`K, \ldots, 0`$ の $`K+1`$ 成分）をそのまま `Bands (K+1) 1` の鍵に使う。

- wy-wo-por の分類 `atomsClassified M MO n D`（Bool の判定、$`D = K`$）はすでに証明されている。基、予備は「鍵 $`\le`$ 写した鍵」、継ぎ目は「新しい鍵 $`\lt`$ 写した制御の鍵、かつ末列への古い原子が覆う」である。
- `Bands` では、古い原子の関係を `weaken` で新しい鍵まで下げてから `reflect` を使えばよい。帯が 1 本なので、`Earlier` は鍵の比較だけになる。
- 最初の子の山は、帯 1 本の模型の clique で読める。

これで $`a(K+1) \le \mu(K+1, 1) \lt \mathrm{scale}(K+1) = b(K+2)`$ が出る。種ごとの等号には足りないが、全体の順序型 $`\sup_D a(D) = \sup_D b(D)`$ には足りる。

書き直しが要るのは、Phyrion の `Splice`（反復の予備）と wy-wo-por の `Descent` のうち、`KeyReflection.R` を使う部分である。`Splice.Holds` は $`\omega_1`$ の関係に固定されていて、抽象化されていない。WO-PTO-Lean の `StaticSplice`（`attach`、`splice_step`、`Bands.reflect` を使う圧縮）が手本になる。

## 3. 下界 $`b(D) \le a(D)`$ の道

$`b(D)`$ も $`a(D)`$ も、同じ辞書式の順序の順序型である。したがって

```math
\mathrm{Std}_{\mathrm{weak}}(S_D) \subseteq \mathrm{Std}_{\mathrm{official}}(S_D)
```

（weak の子孫はどれも公式の子孫）を示せば $`b(D) \le a(D)`$ である。

| $`K`$ | 標本 | weak の標準形 | 公式の標準形でないもの | 公式の標準形 | weak の標準形でないもの |
|---|---|---:|---:|---:|---:|
| 0 | 幅優先 | 837 | 0 | 837 | 0 |
| 1 | 幅優先 | 1499 | 0 | 1499 | 43 |
| 2 | 幅優先 | 1499 | 0 | 1499 | 39 |
| 3 | 幅優先 | 1499 | 0 | 1499 | 39 |
| 1, 2, 3 | 乱歩 | 2768, 1664, 1086 | 0 | 同 | 17, 0, 0 |

- 試験：[tools/std-incl.cjs](../tools/std-incl.cjs)。標準形の判定は「$`t[n] \le u \lt t[n+1]`$ なら $`t[n+1]`$ に下りる」再帰。自己検査の失敗は 0。
- weak の展開の数値計算の実装は、Phyrion の Lean の `OmegaY.Expansion.expand` と 23985 回の展開で一致した。

### 3.1 局所の形 (L)

順位で言えば、次の (L) から $`b(D) \le \mathrm{rank}_{\mathrm{off}}(S_D)`$ が出る（weak の順位 $`\rho`$ は `first_cofinal` で $`\rho(s) = \sup_n (\rho(s[n]) + 1)`$ なので、$`\rho \le \mathrm{rank}_{\mathrm{off}}`$ を weak の標準形の上の帰納法で示す）。

> (L) weak の標準形 $`s`$ と $`n \ge 1`$ について、$`s[n]_{\mathrm{weak}} = s[n]_{\mathrm{off}}`$、または $`s[n]_{\mathrm{weak}}`$ は $`s[n]_{\mathrm{off}}`$ の公式の真の子孫。

数値（[tools/local-desc.cjs](../tools/local-desc.cjs)、幅優先 800 個、長さ 8 以下、値 60 以下）：$`K = 1, 2, 3`$ で展開 2265 回、違うもの 45 回、(L) の失敗 0。乱歩（150 本 × 40 歩）でも失敗 0。

違う 45 回の形：

- 最初に違う位置 $`p`$ で、いつも公式の値が大きい。
- 公式の道は、位置 $`p`$ の値を 1 ずつ下げる（「末項を消す」と「$`[1]`$」の繰り返し）。$`[1]`$ が末項を 1 減らすのは、区画 0 の列が減一の山の列に一致すること（03-official-rule §2.1）による。
- 仮説 H：共通の前の部分を $`P`$、weak の位置 $`p`$ の値を $`w`$ として、$`s[n]_{\mathrm{weak}} = (P, w+1)[m]_{\mathrm{off}}`$ がある $`m`$ で成り立つ。45 回のうち 23 回で成り立つ（$`m = n-1, n, n+1`$）。例：$`(1,3,3)[n]_{\mathrm{weak}} = (1,3,2,5,5)[n-1]_{\mathrm{off}}`$（$`n = 2, 3`$）。
- 残り 22 回では、差が入れ子になる。例：$`(1,3,3,3)[2]_{\mathrm{weak}} = (1,3,3,2,5,5,4,9,9)`$、$`(1,3,3,3)[2]_{\mathrm{off}} = (1,3,3,2,5,8,10,15,23)`$。

(L) の証明には、公式の展開の動きの補題（全域性、写しの数についての単調性、どの形の列で weak と一致するか）が要る。wy-wo-por にはこれが無い（整礎性の証明は展開の結果の山の分類だけを使う）。

続きは [04-lower.md](04-lower.md)：違いの二つの仕組み（すき間の充填、すき間の段の数）、$`K = 1, 2, 3`$ の乱歩で違う展開 1123 回すべてで (L) が成り立つこと、公式の道の形（仮説 H とその入れ子）。上の「$`K = 1, 2, 3`$ で展開 2265 回」は、実際には $`K = 1`$ だけの数値だった。

(L) は要らなくなった（2026-12-15、[05-chain.md](05-chain.md)）。2 つの仮説 (D)「$`s[k]_{\mathrm{w}} \le s[k]_{\mathrm{off}}`$」と (E′)（weak と公式の展開が違う場合だけの主張）から包含が出ることを Lean で証明した（`WyPto.Chain.official_of_weak`、`omegaType_eq_weak_of`）。

別の道（2026-12-15 に調べて、上の前の版の記述を直した）：WO-PTO-Lean の下界 $`\mathrm{scale}(K) \le b(K+1)`$（$`K \ge 1`$）は、辞書式の埋め込みではない。公平な順序 `Fair.Lt K r` の降下を、weak の展開の子孫関係 `Desc` でまねる模擬である（`TableBound.Seven`、`HelperTravel.simulate`）。模擬に出てくる列は、模擬の途中で実際の展開から作られる。決まった像は無いので、像を計算して公式の標準形かを確かめる、という試験はできない。模擬の本体（`Row*`、`Table*`、`Helper*`、`Public*`）は約 11800 行で、weak の展開の山の性質の上に作られている。模擬の基本の操作 $`[1]`$ でも、weak と公式は違うことがある：weak の標準形の幅優先 1500 個で、$`s[1]`$ が違うのは 13 / 1404 個、$`s[2]`$ と $`s[3]`$ は 24 / 1404 個（例：$`(1,3,3,3)[1]`$ は weak で $`(1,3,3,2,5,5)`$、公式で $`(1,3,3,2,5,8)`$）。この道は、模擬を公式の規則で作り直すことになる。

$`K \ge 2`$ の weak（2026-12-15、[08-kk.md](08-kk.md)）：weak の展開は、$`K = 1, 2, 3`$ の標本で、公式の規則に 3 つの局所的な変更（上がる条件に marker を加える、すき間の父を行の中の父にする、入れ子の世代の数を行の中の父で数える）を加えた規則と一致した。同時に、$`K = 1`$ の予想 W と仮定 (I$`_{\mathrm{w}}`$)（[06-k1.md](06-k1.md)）が偽と分かった。$`K = 1`$ の帰着は marker の規則で立て直した（[09-k1mk.md](09-k1mk.md) の定理 9.11）。(I$`_{\mathrm{w}}`$) は要らなくなり、残る仮定は、予想 W′ と、山の段の対応の主張（再構成、$`W`$ の山、写し $`\Psi`$ の性質）である。

$`K \ge 2`$ への拡張は [10-kk.md](10-kk.md) と [11-ss.md](11-ss.md) で行った（2026-12-15）。$`K = 1`$ の骨組みの主張は $`K = 2, 3, 4`$ の標本で外れが無い。紙の上では、(Mono)（10-kk の命題 10.8、10.9、10.14）、写し $`\Psi`$ が $`\lhd`$ を保つこと（10-kk §5）、SS（11-ss の命題 10.23）を $`K`$ に依らず示した。よって、09-k1mk の定理 9.11 は $`K \ge 2`$ でも、同じ仮定のもとで成り立つ。残る仮定は数値だけのもので、[12-leaves.md](12-leaves.md) で、山の段の (TP″)（2 つの写しの手続きの比較）と 06-k1 の補題 5.1 に減らした。とくに、予想 W′（weak = marker の規則）は $`\mathrm{Std}_{\mathrm{off}}`$ の上で定理になった（命題 10.27。Phyrion の weak の写しを、11-ss の補題 10.20 の式と比べる）。公式の規則の (P4) も示した（命題 10.31）。

## 4. Lean

### 4.1 構成

- `lakefile.toml`：WO-PTO-Lean（rev e198ad4。2026-12-14 に b13ce44 から上げた）に依存する。Mathlib は v4.33.1（wy-wo-por と同じ版、共有の場所のもの）。WO-PTO-Lean はこの版の上でもビルドできた。
- `WyPto/Official/`：wy-wo-por（rev 6db72e0）の `OmegaY/Official/` を写したもの。import の名前だけ変えた（[NOTICE](../NOTICE)）。WO-PTO-Lean の `OmegaY` の上でそのまま通り、`FinalStageF.wellFounded_step` は標準の公理だけに依る。
- `WyPto/Band/Sorted.lean`：脚の原子の鍵は単調で、親の列以下（`atoms_sorted`、`tfit_tmpl`）。増加するラベルのもとで、鍵は親のラベルに収まる（`fits_of_tfit`）。
- `WyPto/Band/Splice.lean`：Phyrion の反復の予備（`iterated_reservoirs`）の、帯 1 本の模型 `W : Bands m 1 X` 版。帯 1 本の `Bands.reflect` は、Phyrion の `finite_reflection` が返すものをすべて返す（`band_reflection`）。継ぎ目の要求の鍵が制御の鍵より小さいという条件が、`Earlier` と同じ形である。違いは、関係を弱めるときに鍵が親に収まる必要があることだけで、新しい原子と要求に `TFit` を仮定として付けた。
- `WyPto/Band/Descent.lean`：wy-wo-por の `Descent` の模型版。`classifiedB s n D`（wy-wo-por で証明済み）があれば、`s` の表現から `s[n]` の表現が、ラベルを `s` の末尾のラベルより下にして得られる（`descent`）。
- `WyPto/Band/Rank.lean`：順位の上界。

### 4.2 上界の定理

$`\mathrm{rank}(s)`$ を公式の展開関係（$`t = s[n]`$、$`s`$ は空でない）での $`s`$ の順位とする。

```math
\mathrm{rank}([1, n]) \le \mu(D+1, 1) \le \mathrm{scale}(D+1) = b(D+2) \lt \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}}) \quad (D = \mathrm{dimOf}([1, n]))
```

したがって

```math
\sup_n \mathrm{rank}([1, n]) \le \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}}) = |\mathrm{ACA}_0 + \textstyle\bigcup_K T_K|_{\mathrm{WO}}
```

（`official_le_weak`、`official_le_pto`）。証明の流れ：

1. 長さ 2 の列は、模型の初めの関係の両端 $`p \lt E`$ で表現できる（`repTwo`）。
2. 表現できる列の順位は、末尾のラベルの位置 + 1 以下（`rank_le_label`、展開関係の整礎性による帰納法）。
3. 最小の模型（`minimum`）を取ると $`\mu(D+1, 1)`$ 以下。あとは WO-PTO-Lean の `scale_lub`、`Final.scale_eq seven`、`rho_lt`、`omega_exact`。

### 4.3 残り

- 順位と順序型：上の定理は展開関係の順位についての主張である。「標準形の辞書式の順序型」と等しいと言うには、公式の展開について、全域性（`expand` が失敗しない）、コピー数についての prefix の単調性、辞書式の減少が要る。wy-wo-por は全域性を示していない。`Build.lean` には `throw` が 15 か所ほどあり、燃料つきの探索もある。
  - 全域性は証明した（2026-12-14、`WyPto/Total/Main.lean` の `expand_total_legal`、[02-totality.md](02-totality.md) §5）。
  - prefix、辞書式の減少、種の一歩も証明し、生成された列の辞書式の順序型が種の順位の上限に等しいことを示した（2026-12-14、[03-order.md](03-order.md)）。よって $`\mathrm{otp}(\omega\text{-Y}_{\mathrm{official}}) \le \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})`$ は順序型の主張として成り立つ（`WyPto.Dyn.omegaType_le_weak`）。
- 下界（§3）：(D)、(E′) を仮定した証明は Lean で済んだ（[05-chain.md](05-chain.md)）。(D)、(E′) の証明が残る。紙の上では、(D)、(E′) は、すべての $`K`$ で、§3 の最後の段落の数値だけの仮定に帰着した。

## 5. 危うい点

- 数値の試験は証明ではない。標本は列の長さ 14 以下、値 3000 以下（標準形の標本は 99 以下、$`10^9`$ 以下）、写しの数 1〜3。
- 帯の一致は、wy-wo-por の $`\omega_1`$ 版の分類からは直接出ない。鍵の最上位の成分は帯の番号ではなく根の列だからである。証明では帯を追い直す必要がある。
- 包含 §3 は、(D)、(E′)（[05-chain.md](05-chain.md)）に帰着した。この 2 つの証明はまだ無い。
