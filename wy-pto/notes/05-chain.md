# 包含の帰着：連鎖の論法と仮説 (D)、(E′)

調べた日は 2026-12-15 である。記号は [01-plan.md](01-plan.md)、[03-order.md](03-order.md)、[04-lower.md](04-lower.md) に従う。

## 0. 要約

- Lean で次を証明した（[WyPto/Total/Chain.lean](../WyPto/Total/Chain.lean)、公理は標準の 3 つだけ）。2 つの仮説 (D)、(E′)（§4）を仮定すると、weak の標準形はどれも公式の標準形である（$`\mathrm{Std}_{\mathrm{w}} \subseteq \mathrm{Std}_{\mathrm{off}}`$）。したがって
```math
\mathrm{otp}(\omega\text{-Y}_{\mathrm{official}}) = \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}}), \qquad b(D) \le a(D) \quad (D \in \mathbb{N}).
```
- (D)、(E′) は、試したすべての場合で成り立った（§6）。
- [04-lower.md](04-lower.md) の (L) は要らなくなった。(L) は「$`s[k]_{\mathrm{w}}`$ が $`s[k]_{\mathrm{off}}`$ の公式の子孫である」という道の存在を求めた。新しい道は、公式の標準形の閉包（prefix、末項を下げる）と公式の順序（辞書式の順序 = 子孫の順序）を使い、残りを (D)、(E′) に押し込む。
- (E′) は、weak と公式の展開が違う場合にしか意味を持たない（§4）。

## 1. 記号

- $`\mathrm{Std}_{\mathrm{w}}`$、$`\mathrm{Std}_{\mathrm{off}}`$：weak、公式の展開で種 $`(1, D+2)`$ から生成される列の集まり（Lean の `OmegaY.Expansion.Dynamics.Generated`、`WyPto.Dyn.Generated`）。
- $`s[k]_{\mathrm{w}}`$、$`s[k]_{\mathrm{off}}`$：weak、公式の展開。
- $`\le`$、$`\lt`$：列の辞書式の順序（prefix は小さい）。
- 列 $`u`$ と位置 $`p \lt |u|`$ について
```math
u{\uparrow}p = (u_0, \ldots, u_{p-1}, u_p + 1).
```
$`u \lt u{\uparrow}p`$ である。

使う既知の事実：

| 事実 | Lean |
|---|---|
| $`\mathrm{Std}_{\mathrm{off}}`$ は prefix で閉じる | `WyPto.Dyn.Generated.take` |
| $`P \frown (a) \in \mathrm{Std}_{\mathrm{off}}`$、$`1 \le b \le a`$ なら $`P \frown (b) \in \mathrm{Std}_{\mathrm{off}}`$ | `WyPto.Chain.generated_lower_to`（`Generated.lower` の繰り返し） |
| $`s \ne ()`$ なら $`s[m]_{\mathrm{off}} \lt s`$ | `WyPto.Dyn.next_lex` |
| $`\mathrm{Std}_{\mathrm{off}}`$ の上で、$`a \lt b`$ と「$`a`$ は $`b`$ の公式の子孫」は同値 | `WyPto.Dyn.generated_order_iff` |
| weak でも同じ 4 つ | WO-PTO-Lean（`Generated.take`、`next_lex`、`generated_order_iff`） |

最後の 2 つから、$`a, b \in \mathrm{Std}_{\mathrm{off}}`$、$`a \lt b`$ なら、ある $`m`$ で $`a \le b[m]_{\mathrm{off}}`$ となる（子孫への道の最初の一歩）。

## 2. 連鎖の論法

**補題 1**（`generated_of_chain`）. 合法な列 $`u`$ について、次を仮定する。$`u{\uparrow}p \in \mathrm{Std}_{\mathrm{off}}`$ となるどの位置 $`p`$ でも、ある $`m`$ で $`u \le (u{\uparrow}p)[m]_{\mathrm{off}}`$。このとき $`u \in \mathrm{Std}_{\mathrm{off}}`$ である。

証明. $`p = 0, 1, \ldots, |u|`$ について、次を満たす $`c`$ があることを帰納法で示す。
```math
c \in \mathrm{Std}_{\mathrm{off}}, \qquad u \le c, \qquad c|_p = u|_p.
```
$`|_p`$ は長さ $`p`$ の prefix である。

- $`p = 0`$：$`u = (1, u_1, \ldots)`$ なら、種 $`(1, u_1 + 2)`$ が $`u`$ 以上である。$`|u| \le 1`$ なら種 $`(1, 2)`$。
- $`p \to p + 1`$：$`|c| \le p`$ なら $`c`$ は $`u`$ の真の prefix で $`c \lt u`$ となり、矛盾する。$`c_p \lt u_p`$ でも $`c \lt u`$ で矛盾する。$`c_p = u_p`$ なら同じ $`c`$ でよい。$`c_p \gt u_p`$ のとき：
  - $`c|_{p+1} = u|_p \frown (c_p)`$ は prefix なので $`\mathrm{Std}_{\mathrm{off}}`$ に入る。末項を $`u_p + 1`$ まで下げて $`v = u{\uparrow}p \in \mathrm{Std}_{\mathrm{off}}`$。
  - 仮定から $`u \le v[m]_{\mathrm{off}} =: c'`$。$`c' \in \mathrm{Std}_{\mathrm{off}}`$ で、$`c' \lt v`$ である。
  - $`u \le c' \lt u{\uparrow}p`$ から $`c'|_{p+1} = u|_{p+1}`$ が出る（`take_succ_eq_of_lex`）。
- $`p = |u|`$ で $`u = c|_{|u|}`$ となり、prefix で閉じるので $`u \in \mathrm{Std}_{\mathrm{off}}`$。∎

## 3. 仮説 (E) と包含

**仮説 (E)**（`HypE`）. $`s \in \mathrm{Std}_{\mathrm{w}} \cap \mathrm{Std}_{\mathrm{off}}`$、$`k \in \mathbb{N}`$、$`u = s[k]_{\mathrm{w}}`$、位置 $`p \lt |u|`$、$`v = u{\uparrow}p`$ とする。$`v \in \mathrm{Std}_{\mathrm{off}}`$ かつ $`v \le s`$ なら、ある $`m`$ で $`u \le v[m]_{\mathrm{off}}`$。

**定理 2**（`official_of_weak`）. (E) を仮定すると $`\mathrm{Std}_{\mathrm{w}} \subseteq \mathrm{Std}_{\mathrm{off}}`$。

証明. 種からの weak の道 $`y_0 \to y_1 \to \cdots \to y_N`$ の長さ $`N`$ の帰納法で、$`y_N \in \mathrm{Std}_{\mathrm{off}}`$ を示す。種は両方の標準形である。$`s = y_{N-1} \in \mathrm{Std}_{\mathrm{off}}`$、$`u = y_N = s[k]_{\mathrm{w}}`$ とし、補題 1 を使う。$`v = u{\uparrow}p \in \mathrm{Std}_{\mathrm{off}}`$ とする。

- $`s \lt v`$ のとき：$`s`$ と $`v`$ は公式の標準形なので、ある $`m`$ で $`s \le v[m]_{\mathrm{off}}`$。weak の展開は辞書式で下がるので $`u \lt s`$。よって $`u \le v[m]_{\mathrm{off}}`$。
- $`v \le s`$ のとき：(E) そのものである。∎

## 4. (E) の分解

**仮説 (D)**（`HypD`）. $`s \in \mathrm{Std}_{\mathrm{w}} \cap \mathrm{Std}_{\mathrm{off}}`$ なら、どの $`k`$ でも $`s[k]_{\mathrm{w}} \le s[k]_{\mathrm{off}}`$。

**仮説 (E′)**（`HypCore`）. (E) と同じ $`s, k, u, p, v`$ で、さらに次を仮定する。

```math
v \in \mathrm{Std}_{\mathrm{off}}, \qquad v \notin \mathrm{Std}_{\mathrm{w}}, \qquad v \lt s, \qquad v \le t := s[k]_{\mathrm{off}}.
```

このとき、ある $`m`$ で $`u \le v[m]_{\mathrm{off}}`$。

$`u \lt v \le t`$ なので、(E′) の場合では $`u \ne t`$ である。つまり (E′) は、weak と公式の展開が違う場合だけの主張である。

**定理 3**（`hypE_of`）. (D) と (E′) から (E) が出る。

証明. (E) の場合を 4 つに分ける。

1. $`v = s`$：(D) で $`m = k`$。
2. $`v \lt s`$、$`v \in \mathrm{Std}_{\mathrm{w}}`$：$`u \lt v`$ はどちらも weak の標準形なので、ある $`m`$ で $`u \le v[m]_{\mathrm{w}}`$。$`v`$ は両方の標準形なので、(D) から $`v[m]_{\mathrm{w}} \le v[m]_{\mathrm{off}}`$。
3. $`v \lt s`$、$`v \notin \mathrm{Std}_{\mathrm{w}}`$、$`t \lt v`$：$`t`$ と $`v`$ は公式の標準形なので、ある $`m`$ で $`t \le v[m]_{\mathrm{off}}`$。(D) から $`u \le t`$。
4. 残り：(E′) そのものである。∎

## 5. 帰結

| 定理 | 主張 |
|---|---|
| `omegaType_eq_weak_of` | (D)、(E′) から $`\mathrm{otp}(\omega\text{-Y}_{\mathrm{official}}) = \mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})`$ |
| `b_weak_le` | (E) から、各種 $`(1, D+2)`$ の下で $`b(D) \le a(D)`$ |

等号の $`\le`$ の向きは、[03-order.md](03-order.md) の `omegaType_le_weak` である。WO-PTO-Lean の `OmegaY.PTO.omega_exact` と合わせると、(D)、(E′) のもとで公式の ω-Y の順序型も $`\sup_K |\mathrm{ACA}_0 + \text{(theoryAt } K)|_{\mathrm{WO}}`$ になる。

## 6. 数値

標本は [04-lower.md](04-lower.md) §3 と同じ作り方である（weak の展開で、種 $`(1, K+3)`$ から幅優先か乱歩）。展開は $`k = 1, 2, 3`$。どの表でも失敗は 0 である。

### 6.1 (D)

[tools/l-dw.cjs](../tools/l-dw.cjs)。標本の列と、そこから作った $`u{\uparrow}p`$（標準形とは限らない合法な列）の両方で、$`v[m]_{\mathrm{w}} \le v[m]_{\mathrm{off}}`$ を確かめた。

| $`K`$ | 標本 | 確かめた展開 |
|---|---|---:|
| 1 | 幅優先 800 個 | 15561 |
| 1 | 乱歩 150 本 × 40 歩 | 86856 |
| 2 | 乱歩 | 55902 |
| 3 | 乱歩 | 26075 |
| — | 無作為な合法な列（長さ 2〜8、値 1〜9） | 10739 |

公式の出力に $`2^{53}`$ を超える値がある展開は除いた（$`K = 3`$ で 172 回、合法な列で 19 回）。

### 6.2 (E)

[tools/l-e.cjs](../tools/l-e.cjs)。$`v \in \mathrm{Std}_{\mathrm{off}}`$ を仮定しない強い形（$`|s| - 1 \le p \lt |u|`$、$`v \le s`$ のすべての $`p`$）で確かめた。標本の $`s`$ はどれも公式の標準形でもあった。

| $`K`$ | 標本 | 場合 | うち $`u \ne t`$ |
|---|---|---:|---:|
| 1 | 幅優先 3000 個 | 45774 | 970 |
| 1 | 乱歩 | 80106 | 4627 |
| 2 | 乱歩 | 54456 | 3111 |

$`K = 3`$ の乱歩は、40 分の制限時間で打ち切られて結果が出なかった（公式の展開の値が大きく、計算が重い）。$`K = 3`$ では §6.3 の (E′) の場合だけを確かめた。

### 6.3 (E′)

[tools/l-core.cjs](../tools/l-core.cjs)。標準形かどうかは、種 $`(1, v_1 + 1)`$ から、$`v`$ 以上で最小の子へ下りていく貪欲法で判定した（辞書式の順序が子孫の順序なので、これで決まる）。$`q`$ を $`u`$ と $`t`$ が最初に違う位置とする。

| $`K`$ | 標本 | 違う展開 | (E′) の場合 | 成り立つ |
|---|---|---:|---:|---:|
| 1 | 幅優先 3000 個 | 137 | 203 | 203 |
| 1 | 乱歩 | 422 | 546 | 546 |
| 2 | 乱歩 | 364 | 472 | 472 |
| 3 | 乱歩 | 200 | 259 | 259 |

- $`K = 3`$ では、値が $`2^{53}`$ を超える 87 回を除いた（weak の実装が Number で計算するため）。
- $`p - q`$ は 0〜4、$`m - k`$ は −2〜2 だった。
- 例：$`s = (1,3,3)`$ では $`q = 4`$、$`v = (1,3,2,5,5)`$ で、$`s[k]_{\mathrm{w}} = v[k-1]_{\mathrm{off}}`$ である（$`k = 2, 3`$）。

## 7. $`K = 1`$ での違いの形

$`K = 1`$ の違う展開（幅優先 800 個で 45、3000 個で 137、乱歩で 422）について、出力の正準の山を weak と公式で比べた（[tools/l-mountain.cjs](../tools/l-mountain.cjs)）。

- どの展開でも、どの列でも、行の集まりは同じだった。
- 違うのは、いくつかの節点の父の列だけで、どの節点でも公式の父の列の方が右にあった。
- 違う節点は、公式の規則（[koteitan/wy-wo-por notes/03-official-rule.md](https://github.com/koteitan/wy-wo-por/blob/main/notes/03-official-rule.md) §2.4 の場合 2）で根の行を写すすき間の段である。§4 の表の「すき間の父」の行のとおり、公式は「根の行での列 $`x`$ の節点の父の列」（最下行ではひとつ左の列）の像を使い、weak は「制御の辺の父の列」の像を使う。

$`K = 1`$ の山の行は有限とは限らない。$`(1,4)`$ の行は $`\omega^2`$ まであり、その子孫は $`\omega^2`$ 未満の行を持つ（例：$`(1,3,10)`$ の列 2 は行 $`\omega + 1`$、$`\omega \cdot 2`$ を持つ）。したがって $`K = 1`$ の公式の展開は、水準 2 の帯 $`[j\omega, (j+1)\omega)`$ ごとの場合 1、2（03-official-rule §2.4）と、有限の差の行の写しだけで書ける。場合 3、4 は起こらない。

### 7.1 区画ごとの自己相似（仮説 H1）

weak の展開を区画ごとに見ると、2 つ目の区画からは公式の展開と同じ形をしている。$`s \in \mathrm{Std}_{\mathrm{w}}`$ について

```math
W = s[1]_{\mathrm{w}} \frown (b + 1), \qquad b = \bigl(s[2]_{\mathrm{w}}\bigr)_{|s[1]_{\mathrm{w}}|}
```

とおく（$`b`$ は、区画 1 で写した列 $`x_0`$ の値）。

> **H1.** $`n \ge 2`$ なら $`s[n]_{\mathrm{w}} = W[n-1]_{\mathrm{off}}`$。

[tools/l-h1.cjs](../tools/l-h1.cjs) で $`n = 2, 3, 4`$ を確かめた。失敗は 0 である。$`W`$ が公式の標準形かどうかは、次のようにきれいに分かれた。

| $`K`$ | 標本 | 式 | H1 | すべて一致：$`W`$ は標準形でない | どこかで違う：$`W`$ は標準形 | $`s[1]_{\mathrm{w}}`$ が公式の標準形 |
|---|---|---:|---:|---:|---:|---:|
| 1 | 幅優先 800 個 | 755 | 755 | 738 | 17 | 755 |
| 1 | 幅優先 3000 個 | 2871 | 2871 | 2819 | 52 | 2871 |
| 1 | 乱歩 | 3075 | 3075 | 2886 | 189 | 3075 |
| 2 | 乱歩 | 2327 | 2327 | 2168 | 159 | 2327 |
| 3 | 乱歩 | 1168 | 1168 | 1107 | 61 | 1168 |

「すべて一致」は $`n = 2, 3, 4`$ で $`s[n]_{\mathrm{w}} = s[n]_{\mathrm{off}}`$ のこと、「どこかで違う」はその否定である。weak の展開の値が $`2^{50}`$ を超える式は除いた。

さらに、$`s[2]_{\mathrm{w}} \ne s[2]_{\mathrm{off}}`$ の式で、最初に違う位置 $`q`$ を $`L = |s[1]_{\mathrm{w}}|`$（区画 1 で写した列 $`x_0`$ の位置）と比べた（乱歩、[tools/l-gpos.cjs](../tools/l-gpos.cjs)）。

| $`K`$ | $`s[1]_{\mathrm{w}} = s[1]_{\mathrm{off}}`$、$`q = L`$ | $`s[1]_{\mathrm{w}} \ne s[1]_{\mathrm{off}}`$、$`q \lt L`$ | ほか |
|---|---:|---:|---:|
| 1 | 145 | 44 | 0 |
| 2 | 119 | 42 | 0 |
| 3 | 67 | 22 | 0 |

どの場合も位置 $`q`$ では公式の方が大きい。

H1 が成り立つ理由の見当：$`W`$ の根は区画 1 の境界の列にあり、$`W`$ の悪い部分は weak の区画 1 そのものである。公式の規則は、すき間の段の父に「根の行の節点の父の列」を使う（03-official-rule §2.3 の $`C \ne \bot`$）。区画 1 のその節点は weak が置いたすき間の節点で、父は weak の選んだ列である。したがって、公式の規則で $`W`$ を写すと、weak の選び方がそのまま次の区画へ写る。

H1 から、包含の別の分け方が出る。

- (F) $`s[1]_{\mathrm{w}} \in \mathrm{Std}_{\mathrm{off}}`$。
- (G) ある $`n \ge 2`$ で $`s[n]_{\mathrm{w}} \ne s[n]_{\mathrm{off}}`$ なら $`W \in \mathrm{Std}_{\mathrm{off}}`$。

(F)、(G)、H1 があれば、$`s[n]_{\mathrm{w}}`$ は $`n = 1`$ で (F)、$`n \ge 2`$ で $`s[n]_{\mathrm{off}}`$ に等しいか $`W[n-1]_{\mathrm{off}}`$ に等しいので、どれも公式の標準形である。weak の道の長さの帰納法で包含が出る。

$`s[1]_{\mathrm{w}} = s[1]_{\mathrm{off}}`$ の場合は、(F) は自明で、(G) は (D) と閉包から出る。上の表のとおり $`q = L`$ で公式の方が大きいので、$`W = s[1] \frown (b + 1)`$ は $`s[2]_{\mathrm{off}}|_{L+1}`$ の末項を下げたものだからである。残るのは $`s[1]_{\mathrm{w}} \ne s[1]_{\mathrm{off}}`$ の場合（区画 1 の中で違う場合）である。その場合も、[tools/l-chain.cjs](../tools/l-chain.cjs) で見た道は同じ形をしている。区画 1 の中の最初に違う列 $`q`$ で $`V = u|_q \frown (u_q + 1)`$ を取ると、$`V[m]_{\mathrm{off}}`$ が $`u`$ の続きを作る。例：$`(1,3,3,3)[2]_{\mathrm{w}}`$ では $`V = (1,3,3,2,5,6)`$ のあと $`W = (1,3,3,2,5,5,5)`$ で、$`W[1]_{\mathrm{off}} = (1,3,3,3)[2]_{\mathrm{w}}`$ である。

### 7.2 (D) の $`K = 1`$ の証明の形

§7 の形から、(D) の $`K = 1`$ の証明は次の 3 つに分かれる見込みである。

1. 行が同じこと。
2. すき間でない節点の父が同じこと。
3. 最初に違う列で、公式の父の値が weak の父の値以上であること（父の列が同じ行の祖先の関係にある）。

## 8. 残り

包含（したがって順序型の等号）に残るのは、次のどちらかの組の証明である。

| 組 | 中身 | Lean |
|---|---|---|
| (D) と (E′) | §4 | 仮定から等号を出す部分は済み（`omegaType_eq_weak_of`） |
| (F)、(G)、H1 | §7.1。$`s[1]_{\mathrm{w}} = s[1]_{\mathrm{off}}`$ なら (G) は (D) から出る | まだ |

どちらの組も、紙の証明には次の 3 つが要る。

1. weak の展開を、公式の規則と同じ言葉（下の部分の項目、すき間の段、上の部分）で列ごとに書くこと。
2. 両方の規則で「組み立てた山が、出力の列の正準の山に一致する」こと。これは Lean で証明済みである。公式は `OmegaY.Official.Recon.FinalStageF.reconstructionHolds`（wy-pto の `WyPto/Official/Recon/`、wy-wo-por から）、weak は WO-PTO-Lean の `OmegaY.Expansion.expandDiagram_reconstruct` である。
3. その上での比較：行が同じこと（$`K = 1`$）、すき間でない節点の父が同じこと、すき間の父の値の大小（(D)）、区画 2 からの写しが公式の写しと一致すること（H1）。

1 は、全域性の証明（`WyPto/Total/`）と同じ程度の量になる見込みである。$`K = 1`$ での 1 は [06-k1.md](06-k1.md) で進めている。
