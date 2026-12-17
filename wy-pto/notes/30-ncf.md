# (U) を交差する親の主張 (NCF) に帰着する

2026-12-16。[29-sa.md](29-sa.md) の続き。記号は [28-fj.md](28-fj.md) §8 と 29-sa に従う（$`\ell = (i, \lambda)`$、$`\Lambda`$、$`\Gamma_\ell`$、$`V_\ell`$、左下、(U)）。29-sa では (U) の最小反例を (S$`_a`$)、(S$`_b`$) と場合 A、B に分けたが、ここではそれらを通らずに、(U) を最上の節点の P の森の性質 (NCF) から出す。

## 1. 行の単調性

行の公式は $`\mathrm{row}\,u^+ = \mathrm{B}(\mathrm{row}\,u, \mathrm{row}\,P(u))`$ である。行 $`a`$ と $`a' \le a`$ について、$`a \ne a'`$ なら $`e(a, a')`$ を係数が異なる最大の指数とし、$`J(a, a') = e(a, a') + 1`$、$`a = a'`$ なら $`J(a, a') = 0`$ とする。$`\mathrm{B}(a, a')`$ は、$`a`$ の指数 $`J(a, a')`$ 以上の項に $`\omega^{J(a, a')}`$ を足したものである（指数がそれより小さい項は捨てる）。

**補題 10.182**（行の単調性）. 節点 $`\nu`$、$`\ell`$ に $`\nu^+`$、$`\ell^+`$ があり、$`\mathrm{row}\,\nu \le \mathrm{row}\,\ell \lt \mathrm{row}\,\nu^+`$、$`\mathrm{row}\,P(\nu) \le \mathrm{row}\,P(\ell)`$ なら、$`\mathrm{row}\,\nu^+ \ge \mathrm{row}\,\ell^+`$ である。

証明. $`a = \mathrm{row}\,\nu`$、$`\lambda = \mathrm{row}\,\ell`$、$`J_\nu = J(a, \mathrm{row}\,P(\nu))`$、$`J_\ell = J(\lambda, \mathrm{row}\,P(\ell))`$ とする。$`a \le \lambda \lt \mathrm{B}(a, \mathrm{row}\,P(\nu))`$ なので、$`\lambda`$ と $`a`$ は指数 $`J_\nu`$ 以上の係数が等しい。

$`J_\nu \ge J_\ell`$ を示す。$`J_\ell = 0`$ なら明らかなので、$`J_\ell \ge 1`$、$`e = J_\ell - 1`$ とする。$`\mathrm{row}\,P(\nu) \le \mathrm{row}\,P(\ell) \lt \lambda`$ である。$`\lambda`$ と $`\mathrm{row}\,P(\nu)`$ が異なる最大の指数は $`e`$ 以上である。実際、$`\mathrm{row}\,P(\ell)`$ と $`\mathrm{row}\,P(\nu)`$ が指数 $`e`$ 以上で一致すれば、指数 $`e`$ で $`\lambda`$ と異なる。一致しなければ、異なる最大の指数 $`f \ge e`$ で $`\mathrm{row}\,P(\nu)`$ の係数は $`\mathrm{row}\,P(\ell)`$ より小さく、$`f \gt e`$ なら $`\mathrm{row}\,P(\ell)`$ は指数 $`f`$ で $`\lambda`$ と等しいので、$`\mathrm{row}\,P(\nu)`$ は指数 $`f`$ で $`\lambda`$ と異なる。$`f = e`$ なら係数は $`\lambda`$ のものより真に小さい。

$`J_\nu \lt J_\ell`$ とすると $`J_\nu \le e`$ で、$`a`$ と $`\mathrm{row}\,P(\nu)`$ は指数 $`e`$ 以上で一致し、$`\lambda`$ と $`a`$ も指数 $`e`$ 以上で一致する。よって $`\lambda`$ と $`\mathrm{row}\,P(\nu)`$ は指数 $`e`$ 以上で一致し、前の段落に反する。

$`\lambda`$ と $`a`$ は指数 $`J_\nu`$ 以上で一致するので $`\mathrm{row}\,\nu^+ = \mathrm{B}(a, \mathrm{row}\,P(\nu))`$ は $`\lambda`$ の指数 $`J_\nu`$ 以上の項に $`\omega^{J_\nu}`$ を足したもので、$`J_\nu \ge J_\ell`$ からこれは $`\lambda`$ の指数 $`J_\ell`$ 以上の項に $`\omega^{J_\ell}`$ を足したもの $`\mathrm{row}\,\ell^+`$ 以上である。∎

## 2. 最上の節点と (NCF)

行 $`C`$ について、節点 $`u`$ が**切り口 $`C`$ で最上**であるとは、$`\mathrm{row}\,u \le C`$ で、$`u^+`$ が無いか $`\mathrm{row}\,u^+ \gt C`$ であることをいう（Lean の `frontierAt`）。各列で切り口 $`C`$ で最上の節点はちょうど一つある。次を使う。

- (F1) $`u`$ が切り口 $`C`$ で最上で $`P(u)`$ があれば、$`P(u)`$ も切り口 $`C`$ で最上である（Lean の `Normal.frontierAt_parent`、[OmegaY/Expansion/CanonicalFrontier.lean](https://github.com/koteitan/wy-wo-por/blob/main/OmegaY/Expansion/CanonicalFrontier.lean)。`father_upper_bound` から出る）。よって $`u`$ の P の先祖はどれも切り口 $`C`$ で最上である。
- (F2) $`\mathrm{N}(u)`$ は切り口 $`\mathrm{row}\,u`$ で最上である（定義から）。$`u`$ が最下の節点でなければ、`father_upper_bound` から $`\mathrm{N}(u)`$ は $`\pi(u)`$ か $`\pi(u)^+`$ で、後者は $`\mathrm{row}\,\pi(u)^+ = \mathrm{row}\,u`$ のときに限る。
- (F3) $`P(u)`$ は $`\mathrm{N}(u)`$ か、$`\mathrm{N}(u)`$ の P の先祖である（28-fj §4 (i)）。

> (NCF) 節点 $`x`$、$`y`$ に $`P(x)`$、$`P(y)`$ があり、ある行 $`C`$ でどちらも切り口 $`C`$ で最上とする。$`\mathrm{col}\,P(x) \lt \mathrm{col}\,P(y) \lt \mathrm{col}\,x \lt \mathrm{col}\,y`$ で $`v(P(y)) \ge 2`$ なら、$`P(x)`$ は $`P(y)`$ の真の P の先祖である。

数値（[scratch/ncf2.cjs](../scratch/ncf2.cjs)、乱数 4 組、d5・d6・幅優先 3000 個）. 交差する組 7799 個すべてで成り立った。さらに、$`P(x)`$ はいつも $`P(y)`$ の真の先祖のうち値が $`v(x)`$ より小さい最初のものだった。$`v(P(y)) = 1`$ の組では、$`P(y)`$ に親が無いので外れる（例: $`z = (1,14,97,112,42,139,162,114)`$、$`C = \omega^2`$、$`x = (6, \omega^2)`$、$`y = (7, \omega^2)`$）。交差そのものは起きる（[scratch/ncx.cjs](../scratch/ncx.cjs)、例: $`z = (1,3,6,12,21,27,20)`$、切り口 1 で $`P((5,1)) = (2,1)`$、$`P((6,1)) = (3,1)`$、$`P((3,1)) = (2,1)`$）ので、P の森が交差しないという形では言えない。

## 3. (NCF) から (U)

**定理 10.183**. (NCF) を仮定する。$`\ell^+`$ があれば (U) が成り立つ。よって補題 10.170 から (FJ) が成り立つ（10.170 の使い方では $`\ell = p`$ で $`p^+`$ がある）。

証明. 28-fj の補題 10.172 の最小反例 $`\nu`$ を取る。列 $`c \in V_\ell`$、$`\mathrm{row}\,\nu \le \lambda \lt \mathrm{row}\,\nu^+ \lt \Lambda`$、$`P(\nu)`$ は $`\ell`$ の左下にあり $`v(P(\nu)) \ge 2`$ である。$`\nu`$ と $`\ell`$ は切り口 $`\lambda`$ で最上である。(F1) から $`P(\nu)`$ も切り口 $`\lambda`$ で最上で、列 $`i`$ で最上の節点は $`\ell`$ なので、$`\mathrm{col}\,P(\nu) \lt i`$ である。

$`(\max \Gamma_\ell, \lambda)`$ から $`\ell`$ への P の道は、行が増えないので行 $`\lambda`$ にとどまり、列は $`\Gamma_\ell \cup \{i\}`$ に入る。$`c \notin \Gamma_\ell`$ なので、この道に $`\mathrm{col}\,h \lt c \lt \mathrm{col}\,g`$ となる辺 $`g \to h = P(g)`$ がある。$`g`$ は行 $`\lambda`$ にあり $`g^+`$ の行は $`\lambda`$ より大きいので、切り口 $`\lambda`$ で最上である。$`h`$ は $`\ell`$ か、P を持つ錐の節点なので、$`v(h) \ge 2`$ である（$`\ell^+`$ がある）。

$`x = \nu`$、$`y = g`$、$`C = \lambda`$ として (NCF) を使うと、$`\mathrm{col}\,P(\nu) \lt i \le \mathrm{col}\,h \lt c \lt \mathrm{col}\,g`$ なので、$`P(\nu)`$ は $`h`$ の真の先祖である。$`h`$ の先祖は、錐の道の残り（列 $`i`$ 以上）、$`\ell`$、$`P(\ell)`$、$`P^2(\ell)`$、… なので、$`P(\nu) = P^m(\ell)`$（$`m \ge 1`$）である。P の道で行は増えない（`ParentPath.height_le`）ので $`\mathrm{row}\,P(\nu) \le \mathrm{row}\,P(\ell)`$ で、補題 10.182 から $`\mathrm{row}\,\nu^+ \ge \mathrm{row}\,\ell^+ \ge \Lambda`$ となり、仮定に反する。∎

これで 28-fj §8 の (S) と、29-sa の (S$`_a`$)、(S$`_b`$)、場合 A、B、(E$`_V`$) は要らなくなる。(A) の葉は、(FJ) を通して (NCF) だけに帰着した。

## 4. (NCF) の帰納法

節点の位置を（列、列の中の位置）の辞書式順序で比べ、組 $`(x, y)`$ を（$`y`$ の位置、$`x`$ の位置）の辞書式順序で比べる。(NCF) を、この順序で小さい組について仮定して示す。$`b = \mathrm{col}\,P(y)`$ とする。最上である切り口の範囲は $`[\max(\mathrm{row}\,x, \mathrm{row}\,y), \min(\mathrm{row}\,x^+, \mathrm{row}\,y^+))`$ なので、$`C = \max(\mathrm{row}\,x, \mathrm{row}\,y)`$ としてよい。

**補題 10.184**（(NCF) の帰納の段）. 次の二つの場合を除いて、(NCF) は小さい組の (NCF) から出る。

- (I-c-eq) $`\mathrm{row}\,y = \mathrm{row}\,x`$ で $`\mathrm{col}\,\mathrm{N}(x) \lt b`$。
- (II-c$`^+`$) $`\mathrm{row}\,y \gt \mathrm{row}\,x`$、$`b \le \mathrm{col}\,\mathrm{N}(y) \lt \mathrm{col}\,x`$ で $`\mathrm{N}(y) = \pi(y)^+`$。

証明. 場合 I: $`\mathrm{row}\,y \le \mathrm{row}\,x`$（$`C = \mathrm{row}\,x`$）. (F2) から $`\mathrm{N}(x)`$ は切り口 $`C`$ で最上で、(F1) からその P の道 $`w_0 = \mathrm{N}(x) \to w_1 \to \dots`$ もそうである。(F3) から $`P(x) = w_k`$ となる $`k`$ がある。

- (I-a) $`\mathrm{col}\,w_0 \gt b`$ のとき. 列 $`b`$ 以上にある最後の $`w_j`$ を取る。$`\mathrm{col}\,w_j = b`$ なら、列 $`b`$ で最上の節点は一つなので $`w_j = P(y)`$ で、$`P(x) = w_k`$（$`k \gt j`$）は真の先祖である。$`\mathrm{col}\,w_j \gt b`$ なら、組 $`(w_j, y)`$ は切り口 $`C`$ で交差し、$`w_j`$ の列は $`x`$ の列より小さいので、帰納法の仮定から $`w_{j+1}`$ は $`P(y)`$ の真の先祖で、$`P(x)`$ は $`w_{j+1}`$ かその先祖である。
- (I-b) $`\mathrm{col}\,w_0 = b`$ のとき. $`w_0 = P(y)`$ で、$`P(x)`$ は真の先祖である。
- (I-c-lt) $`\mathrm{col}\,w_0 \lt b`$、$`\mathrm{row}\,y \lt \mathrm{row}\,x`$ のとき. $`x`$ は最下でない（最下なら $`\mathrm{col}\,w_0 = \mathrm{col}\,x - 1 \ge b`$）。$`x^-`$ は切り口 $`[\mathrm{row}\,x^-, \mathrm{row}\,x)`$ で、$`y`$ は $`[\mathrm{row}\,y, \mathrm{row}\,y^+)`$ で最上で、$`\mathrm{row}\,y^+ \gt C`$ なので、組 $`(x^-, y)`$ は切り口 $`\max(\mathrm{row}\,x^-, \mathrm{row}\,y)`$ で交差する（$`\mathrm{col}\,P(x^-) = \mathrm{col}\,w_0 \lt b`$）。帰納法の仮定から $`\pi(x) = P(x^-)`$ は $`P(y)`$ の真の先祖で、(F1) から切り口 $`C = \mathrm{row}\,x`$ で最上である。よって $`\mathrm{row}\,\pi(x)^+ \gt \mathrm{row}\,x`$ で、(F2) から $`w_0 = \pi(x)`$、$`P(x)`$ は $`\pi(x)`$ かその先祖なので $`P(y)`$ の真の先祖である。

場合 II: $`\mathrm{row}\,y \gt \mathrm{row}\,x`$（$`C = \mathrm{row}\,y`$）. $`\mathrm{N}(y)`$ とその P の道 $`w_0 = \mathrm{N}(y) \to w_1 \to \dots`$ は切り口 $`C`$ で最上で、$`P(y) = w_k`$ となる $`k`$ がある。

- (II-a) $`\mathrm{col}\,w_0 \gt \mathrm{col}\,x`$ のとき. 列 $`\mathrm{col}\,x`$ 以上にある最後の $`w_j`$ を取る。$`w_j`$ が列 $`\mathrm{col}\,x`$ にあれば $`w_j = x`$ で、$`P(y)`$ は $`x`$ の真の先祖となるが、$`x`$ の先祖はどれも列 $`\mathrm{col}\,P(x) \lt b`$ 以下にあるので矛盾する。よって $`\mathrm{col}\,w_{j+1} \lt \mathrm{col}\,x \lt \mathrm{col}\,w_j`$ で、$`w_{j+1}`$ は $`P(y)`$ かその前にあるので $`\mathrm{col}\,w_{j+1} \ge b`$、$`v(w_{j+1}) \ge 2`$ である。組 $`(x, w_j)`$ は交差し、$`w_j`$ の列は $`y`$ の列より小さいので、$`P(x)`$ は $`w_{j+1}`$ の真の先祖で、列を比べると $`P(y)`$ の真の先祖である。
- (II-b) $`\mathrm{col}\,w_0 = \mathrm{col}\,x`$ のとき. $`w_0 = x`$ となり、(II-a) と同じく矛盾する。
- (II-c) $`\mathrm{col}\,w_0 \lt \mathrm{col}\,x`$ のとき. $`b \le \mathrm{col}\,w_0`$ で、$`y`$ は最下でない。$`v(\pi(y)) = 1`$ なら $`w_0 = \pi(y) = P(y)`$ で $`v(P(y)) = 1`$ となるので、$`v(\pi(y)) \ge 2`$ である。組 $`(x, y^-)`$ は切り口 $`\max(\mathrm{row}\,x, \mathrm{row}\,y^-)`$ で交差する（$`\mathrm{row}\,x^+ \gt \mathrm{row}\,y`$）。帰納法の仮定から $`P(x)`$ は $`\pi(y)`$ の真の先祖である。$`w_0 = \pi(y)`$ なら、$`P(y)`$ は $`\pi(y)`$ かその先祖で、列が $`P(x)`$ より大きいので、$`P(x)`$ は $`P(y)`$ の真の先祖である。残るのは $`w_0 = \pi(y)^+`$ の場合で、これが (II-c$`^+`$) である。∎

(II-c$`^+`$) では、次の補題で $`P(y)`$ の位置が絞れる。

**補題 10.185**（上の節点の P の道）. 節点 $`u`$ に $`u^+`$ があり、$`u`$ の P の道を $`u = \kappa_0 \to \kappa_1 \to \dots`$ とする。$`C = \mathrm{row}\,u^+`$ とし、$`t^\ast`$ を、$`\kappa_t^+`$ が無いか $`\mathrm{row}\,\kappa_t^+ \gt C`$ となる最小の $`t \ge 1`$ とする。$`1 \le t \lt t^\ast`$ では $`\mathrm{row}\,\kappa_t^+ = C`$ で、$`u^+`$ の P の道の節点は $`\kappa_0^+, \dots, \kappa_{t^\ast - 1}^+`$ のどれかか、$`\kappa_{t^\ast}`$ の P の道の上にある。

証明. `father_upper_bound` から $`\mathrm{row}\,\kappa_t^+ \ge \mathrm{row}\,\kappa_{t-1}^+ \ge C`$ なので、$`t \lt t^\ast`$ では等号である。$`\pi(\kappa_{t-1}^+) = \kappa_t`$ なので、$`\mathrm{N}(\kappa_{t-1}^+)`$ は $`t \lt t^\ast`$ なら $`\kappa_t^+`$、$`t = t^\ast`$ なら $`\kappa_{t^\ast}`$ である。(F3) から $`P(\kappa_{t-1}^+)`$ は $`\mathrm{N}(\kappa_{t-1}^+)`$ の P の道の上にある。$`t = t^\ast`$ から $`t = 1`$ へ順に使う。∎

(II-c$`^+`$) で補題 10.185 を $`u = \pi(y)`$ に使う（$`C = \mathrm{row}\,y`$）。$`P(x)`$ は $`\pi(y)`$ の真の先祖 $`\kappa_r`$ で、切り口 $`C`$ で最上なので $`t^\ast \le r`$ である。$`P(y)`$ が $`\kappa_{t^\ast}`$ の P の道の上にあれば、列を比べて $`P(x)`$ は $`P(y)`$ の真の先祖である。残るのは $`P(y) = \kappa_t^+`$（$`t \lt t^\ast`$）の場合で、そのとき $`\kappa_t^+`$ の P の道が $`\kappa_r = P(x)`$ を通るかどうかは値による。

数値（[scratch/ncfcase.cjs](../scratch/ncfcase.cjs)）. 交差する組を場合で分けると、(II-b) と、$`\mathrm{row}\,y \le \mathrm{row}\,x^-`$ の (I-c-lt) は一度も現れなかった。$`\mathrm{row}\,x^- \lt \mathrm{row}\,y \le \mathrm{row}\,x`$ の組は 782 組（うち $`v(P(x)) \ge 2`$ が 48 組）、(II-c$`^+`$) が 36 組（すべて $`v(P(x)) = 1`$）だった。それらはどれも $`\mathrm{row}\,y = \mathrm{row}\,x`$ で、(I-c-eq) に入る（[scratch/ceq.cjs](../scratch/ceq.cjs)）。例: $`z = (1,3,10,25,54,97,148,191)`$、$`x = (6, 3)`$、$`y = (7, 3)`$、$`P(x) = (1, 1)`$、$`P(y) = (3, 3)`$。ここでは一つ下の組 $`(x^-, y^-) = ((6,2), (7,2))`$ が交差し、$`P(x^-) = (2,2) = P(P(y^-))`$、$`\mathrm{N}(x) = (2,2)`$、$`\mathrm{N}(y) = (3,3) = \pi(y)^+ = P(y)`$ で、$`P((2,2)) = P((3,3)) = (1,1)`$ である。

## 5. 平らな鎖への帰着

### 5.1 (I-c-eq) の整理

**補題 10.186**. (I-c-eq) の組 $`(x, y)`$ で、$`\mathrm{N}(y) = \pi(y)^+`$ かつ $`\mathrm{col}\,\pi(y) \lt \mathrm{col}\,x`$ でなければ、(NCF) は小さい組の (NCF) から出る。$`\mathrm{N}(y) = \pi(y)^+`$ かつ $`\mathrm{col}\,\pi(y) \lt \mathrm{col}\,x`$ なら、$`\pi(y)`$ の P の道を $`\kappa_0 = \pi(y) \to \kappa_1 \to \dots`$ として、$`\pi(x) = \kappa_r`$（$`r \ge 1`$）である。

証明. $`C = \mathrm{row}\,x = \mathrm{row}\,y`$ で、列 $`\mathrm{col}\,x`$ で切り口 $`C`$ で最上の節点は $`x`$ である。$`x`$ は最下でない（10.184 の (I-c-lt) と同じ）。$`y`$ も最下でない（最下なら $`\mathrm{row}\,x = \mathrm{row}\,y = 0`$ で $`x`$ も最下）。$`\mathrm{N}(y)`$ の P の道を $`w_0 = \mathrm{N}(y) \to w_1 \to \dots`$ とし、$`P(y) = w_k`$ とする。(F1)、(F2) から $`w_j`$ はどれも切り口 $`C`$ で最上である。$`\mathrm{col}\,\mathrm{N}(y) = \mathrm{col}\,\pi(y)`$ である。

- $`\mathrm{col}\,\pi(y) = \mathrm{col}\,x`$ のとき. $`w_0 = x`$ で、$`P(y)`$ は $`x`$ の P の道の上にあり、$`b \lt \mathrm{col}\,x`$ なので $`P(x)`$ かその先祖で、列が $`\mathrm{col}\,P(x) \lt b`$ 以下になり矛盾する。
- $`\mathrm{col}\,\pi(y) \gt \mathrm{col}\,x`$ のとき. 列 $`\mathrm{col}\,x`$ 以上にある最後の $`w_j`$ を取る（$`j \lt k`$）。$`\mathrm{col}\,w_j = \mathrm{col}\,x`$ なら $`w_j = x`$ で、前と同じく矛盾する。そうでなければ組 $`(x, w_j)`$ は切り口 $`C`$ で交差し（$`\mathrm{col}\,P(x) \lt b \le \mathrm{col}\,w_{j+1}`$、$`v(w_{j+1}) \ge v(P(y)) \ge 2`$）、$`w_j`$ の列は $`y`$ の列より小さい。帰納法の仮定から $`P(x)`$ は $`w_{j+1}`$ の真の先祖で、$`P(y)`$ は $`w_{j+1}`$ かその先祖なので、列を比べて $`P(x)`$ は $`P(y)`$ の真の先祖である。
- $`\mathrm{col}\,\pi(y) \lt \mathrm{col}\,x`$、$`\mathrm{N}(y) = \pi(y)`$ のとき. $`P(y) = \kappa_s`$ となる $`s`$ がある。組 $`(x^-, y^-)`$ は切り口 $`\max(\mathrm{row}\,x^-, \mathrm{row}\,y^-) \lt C`$ で交差する（$`\mathrm{col}\,\pi(x) = \mathrm{col}\,\mathrm{N}(x) \lt b \le \mathrm{col}\,\pi(y) \lt \mathrm{col}\,x`$、$`v(\pi(y)) \ge v(P(y)) \ge 2`$）ので、$`\pi(x) = \kappa_r`$（$`r \ge 1`$）である。$`\mathrm{col}\,\kappa_r \lt b = \mathrm{col}\,\kappa_s`$ から $`r \gt s`$ で、$`\pi(x)`$ は $`P(y)`$ の真の先祖である。(F1) から $`\pi(x)`$ は切り口 $`C`$ で最上なので $`\mathrm{N}(x) = \pi(x)`$ で、$`P(x)`$ は $`P(y)`$ の真の先祖である。
- $`\mathrm{N}(y) = \pi(y)^+`$、$`\mathrm{col}\,\pi(y) \lt \mathrm{col}\,x`$ のとき. 前の場合と同じく組 $`(x^-, y^-)`$ が交差する（$`v(\pi(y)) \gt v(\pi(y)^+) \ge v(P(y)) \ge 2`$）ので、$`\pi(x) = \kappa_r`$（$`r \ge 1`$）である。∎

### 5.2 平らな鎖の P の道

**補題 10.187**（平らな鎖）. 補題 10.185 の記号で、列 $`S = (s_0, s_1, \dots)`$ を $`j \lt t^\ast`$ なら $`s_j = \kappa_j^+`$、$`j \ge t^\ast`$ なら $`s_j = \kappa_j`$ で定める。各 $`i`$ で、$`s_i`$ の P の道は、列 $`(s_i, s_{i+1}, \dots)`$ の値の真の前置最小値（それより前のどの項よりも値が小さい項）を順に並べたものである。よって $`\mathrm{N}(w) = s_i`$ となる節点 $`w`$ について、$`P(w)`$ は $`j \ge i`$ で $`v(s_j) \lt v(w)`$ となる最初の $`s_j`$ である。

証明. $`i \ge t^\ast`$ なら、$`s_i`$ の P の道は $`(\kappa_i, \kappa_{i+1}, \dots)`$ で値は真に減るので、どの項も前置最小値である。$`i \lt t^\ast`$ なら、補題 10.185 の証明から $`\mathrm{N}(s_i) = s_{i+1}`$ で、記録の柵（28-fj §4 (i)、Lean の `P_of_record_barrier`）から $`P(s_i)`$ は $`s_{i+1}`$ の P の道の上で値が $`v(s_i)`$ より小さい最初の節点である。P の道の値は真に減るので、$`s_i`$ の P の道は $`s_i`$ のあとに $`s_{i+1}`$ の P の道のうち値が $`v(s_i)`$ より小さい部分を並べたものになり、$`i`$ についての下向きの帰納法で主張が出る。後半. $`v(s_j) \lt v(w)`$ となる最初の $`s_j`$ は、それより前の項の値がどれも $`v(w)`$ 以上なので前置最小値で、$`s_i`$ の P の道の上で値が $`v(w)`$ より小さい最初の節点である。∎

### 5.3 (FL) への帰着

**定理 10.188**. 残る場合を次のように置く。

- (I-c-eq$`^+`$) 補題 10.186 の最後の場合. $`u = \pi(y)`$ とする。
- (II-c$`^+`$) 補題 10.184 の場合. $`u = \pi(y)`$ とし、帰納法の仮定（組 $`(x, y^-)`$）から $`P(x) = \kappa_r`$（$`r \ge 1`$）とする。

$`u`$ について補題 10.185、10.187 の $`\kappa`$、$`t^\ast`$、$`S`$ を取り、$`v(s_j) \lt v(y)`$ となる最初の $`s_j`$ を $`s_p`$ とする。(I-c-eq$`^+`$) では $`j \ge r`$ で $`v(s_j) \lt v(x)`$ となる最初の $`s_j`$ を $`s_q`$ とし、(II-c$`^+`$) では $`q = r`$ とする。このとき $`P(y) = s_p`$、$`P(x) = s_q`$ で、組 $`(x, y)`$ の (NCF) は次と同値である。

> (FL) $`p \le m \lt \min(r, t^\ast)`$ となるどの $`m`$ でも $`v(\kappa_m^+) \gt v(s_q)`$。

証明. $`\mathrm{N}(y) = \pi(y)^+ = s_0`$ なので、補題 10.187 から $`P(y) = s_p`$ である。(I-c-eq$`^+`$) では、$`r \lt t^\ast`$ なら $`\mathrm{row}\,\kappa_r^+ = C`$ で $`\mathrm{N}(x) = \kappa_r^+ = s_r`$、$`r \ge t^\ast`$ なら $`\kappa_r`$ は $`\kappa_{t^\ast}`$ かその先祖なので切り口 $`C`$ で最上で $`\mathrm{N}(x) = \kappa_r = s_r`$ である。補題 10.187 から $`P(x) = s_q`$ である。(II-c$`^+`$) では $`x`$ が切り口 $`C = \mathrm{row}\,y`$ で最上なので $`P(x) = \kappa_r`$ も最上で、$`1 \le j \lt t^\ast`$ の $`\kappa_j`$ は $`\mathrm{row}\,\kappa_j^+ = C`$ なので最上でない。よって $`r \ge t^\ast`$ で $`P(x) = s_r`$ である。

$`S`$ の列は真に減るので、$`\mathrm{col}\,s_q = \mathrm{col}\,P(x) \lt b = \mathrm{col}\,s_p`$ から $`q \gt p`$ である。補題 10.187 から、$`s_q`$ が $`s_p`$ の P の道の上にあることは、$`p \le m \lt q`$ のどの $`m`$ でも $`v(s_m) \gt v(s_q)`$ であることと同値である。$`r \le m \lt q`$（(I-c-eq$`^+`$) だけ）では $`s_q`$ の選び方から $`v(s_m) \ge v(x) \gt v(s_q)`$ である。$`t^\ast \le m \lt r`$ では $`s_m = \kappa_m`$ で、$`s_q`$ は $`s_r = \kappa_r`$ の P の道の上にあるので $`v(s_m) \gt v(\kappa_r) \ge v(s_q)`$ である。残るのは $`p \le m \lt \min(r, t^\ast)`$ の $`s_m = \kappa_m^+`$ だけである。∎

(FL) の $`\kappa_m^+`$ は、切り口 $`C`$ で最上の節点で、列は $`\mathrm{col}\,P(x)`$ と $`\mathrm{col}\,x`$ の間にある。矢 $`x \to P(x)`$ が跳び越える列の最上の節点の値が $`v(P(x))`$ より大きいという一般の主張は偽である（[scratch/vb.cjs](../scratch/vb.cjs)、例: $`z = (1,45,27,100,122,97,134,79)`$、$`x = (5,1)`$、$`P(x) = (2,1)`$ で値 26、跳び越える $`(4,1)`$ の値 22）。値 1 の根を跳び越える矢もある。よって (FL) は、$`\kappa_m^+`$ が $`P(y)`$ の P の道の上の平らな節点であることを使って示す必要がある。

数値（[scratch/ceq.cjs](../scratch/ceq.cjs)、[scratch/seqv.cjs](../scratch/seqv.cjs)、[scratch/fl.cjs](../scratch/fl.cjs)、§4 と同じ標本と小さい値の乱数 2 組）. 補題 10.187 の式は、残る組すべてで実際の $`P(x)`$、$`P(y)`$ と一致した。(FL) は外れなかった。(FL) で調べる $`m`$ は、ほとんどの組で $`m = p`$ の一つだけ（そのとき (FL) は $`v(P(y)) \gt v(P(x))`$）で、二つの組は 14 個だった。(I-c-eq$`^+`$) では $`r = t^\ast`$ か $`r = t^\ast - 1`$、(II-c$`^+`$) では $`r = t^\ast + 1`$ だけが現れた。$`v(P(x)) \ge 2`$ の組では、より強く $`v(s_m) \ge v(x)`$（$`p \le m \lt r`$）も成り立った。$`v(P(x)) = 1`$ の組ではこれは外れるが、(FL) は「その範囲の $`\kappa_m^+`$ が列の頂上（値 1）でない」ことになる。

### 5.4 帰納法の仮定を強める

> (NCF$`^+`$) (NCF) の仮定の下で、(1) $`P(x)`$ は $`P(y)`$ の真の P の先祖である。(2) $`P(y)`$ から $`P(x)`$ への P の道の途中の節点（両端を除く）の値はどれも $`v(x)`$ 以上である。(3) $`v(P(x)) \ge 2`$ なら $`v(P(y)) \ge v(x)`$ である。

数値（§2 の標本）. (1)、(2) は 7799 組すべてで成り立った（§2 の「最初のもの」）。(3) は 54 組で外れたが、どれも $`v(P(x)) = 1`$ だった。

**補題 10.189**. 補題 10.184、10.186 で閉じた場合では、小さい組の (NCF$`^+`$) から組 $`(x, y)`$ の (NCF$`^+`$) が出る。

証明. どの場合も (1) はすでに示した。(2)、(3) を確かめる。$`P(x)`$ は $`\mathrm{N}(x)`$ の P の道の上で値が $`v(x)`$ より小さい最初の節点なので、その道で $`P(x)`$ より前の節点の値は $`v(x)`$ 以上である。これを (R) と呼ぶ。

- (I-a)、(I-b). $`w_j = P(y)`$ なら、$`P(y)`$ と、$`P(y)`$ から $`P(x)`$ への途中の節点は $`\mathrm{N}(x)`$ の道で $`P(x)`$ より前にあるので、(R) から (2)、(3) が出る。$`\mathrm{col}\,w_j \gt b`$ なら、組 $`(w_j, y)`$ の (2) から $`P(y)`$ と $`w_{j+1}`$ の途中の値は $`v(w_j) \ge v(x)`$ 以上、$`w_{j+1}`$ から $`P(x)`$ までは (R) による。$`v(P(x)) \ge 2`$ なら $`v(w_{j+1}) \ge v(P(x)) \ge 2`$ なので、組 $`(w_j, y)`$ の (3) から $`v(P(y)) \ge v(w_j) \ge v(x)`$ である。
- (I-c-lt). 組 $`(x^-, y)`$ の (2) から、$`P(y)`$ と $`\pi(x)`$ の途中の値は $`v(x^-) \gt v(x)`$ 以上で、$`\pi(x)`$ から $`P(x)`$ までは (R) による。$`v(P(x)) \ge 2`$ なら $`v(\pi(x)) \ge 2`$ で、(3) から $`v(P(y)) \ge v(x^-) \gt v(x)`$ である。
- (II-a) と、補題 10.186 の $`\mathrm{col}\,\pi(y) \gt \mathrm{col}\,x`$ の場合. 組 $`(x, w_j)`$ の (2)、(3) から、$`w_{j+1}`$ から $`P(x)`$ への途中の値は $`v(x)`$ 以上で、$`v(P(x)) \ge 2`$ なら $`v(w_{j+1}) \ge v(x)`$ である。$`P(y)`$ は $`w_{j+1}`$ か、その途中の節点である。
- (II-c) の $`\mathrm{N}(y) = \pi(y)`$ の場合. 組 $`(x, y^-)`$ について同じ議論で、$`P(y)`$ は $`\pi(y)`$ か、$`\pi(y)`$ から $`P(x)`$ への途中の節点である。
- 補題 10.186 の $`\mathrm{N}(y) = \pi(y)`$ の場合. $`P(y) = \kappa_s`$（$`s \lt r`$）で、組 $`(x^-, y^-)`$ の (2) から $`1 \le j \lt r`$ で $`v(\kappa_j) \ge v(x^-) \gt v(x)`$、$`\kappa_r`$ から $`P(x)`$ までは (R) による。(3) は、$`s \ge 1`$ なら (2) から、$`s = 0`$ なら $`v(\kappa_r) \ge v(P(x)) \ge 2`$ と組 $`(x^-, y^-)`$ の (3) から $`v(\kappa_0) \ge v(x^-) \gt v(x)`$ である。∎

**定理 10.190**. 定理 10.188 の記号で、(I-c-eq$`^+`$)、(II-c$`^+`$) の組 $`(x, y)`$ について、小さい組の (NCF$`^+`$) と次の (G) から (NCF$`^+`$) が出る。

> (G) $`p \lt m \lt \min(r, t^\ast)`$ のどの $`m`$ でも $`v(\kappa_m^+) \ge v(x)`$ で、$`p \lt \min(r, t^\ast)`$ かつ $`v(P(x)) \ge 2`$ なら $`v(\kappa_p^+) \ge v(x)`$ である。

さらに (I-c-eq$`^+`$) では、(G) のうち $`m = r - 1`$ の部分と $`p = r - 1`$ の部分は小さい組の (NCF$`^+`$) から出る。よって (I-c-eq$`^+`$) で残るのは、$`p \le r - 2`$ のときの $`p \lt m \le r - 2`$ の部分と、$`p \le r - 2`$ かつ $`v(P(x)) \ge 2`$ のときの $`m = p`$ の部分である。

証明. 帰納法の仮定（(I-c-eq$`^+`$) では組 $`(x^-, y^-)`$、(II-c$`^+`$) では組 $`(x, y^-)`$）の (2) から、$`1 \le j \lt r`$ で $`v(\kappa_j) \ge v(x^-)`$（(I-c-eq$`^+`$)）、$`v(\kappa_j) \ge v(x)`$（(II-c$`^+`$)）である。$`v(x^-) \gt v(x)`$ に注意する。

(1). 定理 10.188 から (FL) を示せばよい。$`m = p`$ では、$`v(s_q) = 1`$ なら $`v(s_p) = v(P(y)) \ge 2`$、$`v(s_q) \ge 2`$ なら (G) から $`v(s_p) \ge v(x) \gt v(s_q)`$ である。$`p \lt m`$ では (G) から $`v(\kappa_m^+) \ge v(x) \gt v(s_q)`$ である。

(2). 途中の節点は $`p \lt m \lt q`$ の $`s_m`$ である。$`m \ge r`$ なら $`s_q`$ の選び方から、$`t^\ast \le m \lt r`$ なら $`s_m = \kappa_m`$ で上の不等式から、$`m \lt \min(r, t^\ast)`$ なら (G) から、値は $`v(x)`$ 以上である。

(3). $`p \ge r`$ なら $`s_q`$ の選び方から、$`t^\ast \le p \lt r`$ なら上の不等式から $`v(s_p) \ge v(x)`$ で、$`p \lt \min(r, t^\ast)`$ なら (G) による。

後半. $`m = r - 1 \ge 1`$ なら、$`v(\kappa_{r-1}^+) = v(\kappa_{r-1}) - v(\kappa_r) \ge v(x^-) - v(\kappa_r) = v(x)`$ である。$`p = r - 1 = 0`$ で $`v(P(x)) \ge 2`$ なら、$`v(\kappa_1) \ge v(P(x)) \ge 2`$ なので組 $`(x^-, y^-)`$ の (3) から $`v(\kappa_0) \ge v(x^-)`$ で、$`v(\kappa_0^+) = v(\kappa_0) - v(\kappa_1) \ge v(x)`$ である。∎

数値（[scratch/fl.cjs](../scratch/fl.cjs)）. (G) の残りの部分が実際に問われる組は、一つも現れなかった。(I-c-eq$`^+`$) で $`p \le r - 2`$ となる 14 組は、どれも $`p = r - 2`$ で $`v(P(x)) = 1`$ だった（例: $`z = (1,14,97,112,42,139,162,114)`$、$`x = (6, \omega)`$、$`y = (7, \omega)`$、$`S = ((4,\omega), (1,\omega), (0,0))`$、値 2、12、1）。(II-c$`^+`$) の組は、どれも $`p = t^\ast - 1`$ で $`v(P(x)) = 1`$ だった。

### 5.5 帯

行 $`C`$ の最小の指数を $`J`$ とし（$`C = D + \omega^J`$、$`D`$ の項の指数はどれも $`J`$ 以上）、区間 $`[D, C)`$ を $`C`$ の**帯**と呼ぶ。帯の行はどれも、指数 $`J`$ 以上の項が $`D`$ と一致する。

**補題 10.191**（帯）. 節点 $`u`$ が $`\mathrm{row}\,u \lt C`$ で、$`u^+`$ が無いか $`\mathrm{row}\,u^+ \ge C`$ とする。$`\mathrm{row}\,u^+ = C`$ であることは、$`\mathrm{row}\,u \ge D`$ で、$`P(u)`$ があって $`\mathrm{row}\,P(u) \ge D`$ であることと同値である。

証明. $`\mathrm{row}\,u^+ = C`$ なら、$`\mathrm{B}`$ の定義から $`\mathrm{row}\,u`$ の指数 $`J`$ 以上の部分は $`C - \omega^J = D`$ なので $`\mathrm{row}\,u \ge D`$ である。逆向きと残りを示す。$`\mathrm{row}\,u \ge D`$ で $`P(u)`$ があるとする。

- $`\mathrm{row}\,P(u) \ge D`$ のとき. 二つの行は指数 $`J`$ 以上で一致するので、$`\mathrm{J}(\mathrm{row}\,u, \mathrm{row}\,P(u)) \le J`$ である。等号なら $`\mathrm{B} = D + \omega^J = C`$。そうでなければ $`\mathrm{B}`$ は $`\mathrm{row}\,u`$ の指数 $`J`$ 以上の部分 $`D`$ に $`\omega^J`$ より小さいものを足した形で、$`C`$ より小さく、仮定 $`\mathrm{row}\,u^+ \ge C`$ に反する。
- $`\mathrm{row}\,P(u) \lt D`$ のとき. $`D`$ の項の指数は $`J`$ 以上なので、$`\mathrm{row}\,P(u)`$ と $`\mathrm{row}\,u`$ が異なる最大の指数 $`e`$ は $`J`$ 以上で、$`D`$ のその係数は 1 以上である。$`\mathrm{B}`$ は $`D`$ の指数 $`e+1`$ 以上の部分に $`\omega^{e+1}`$ を足したもので、$`D + \omega^J`$ より大きい。

$`\mathrm{row}\,u \lt D`$ なら $`\mathrm{row}\,u`$ の指数 $`J`$ 以上の部分は $`D`$ でないので $`\mathrm{row}\,u^+ \ne C`$ である。∎

数値（[scratch/band.cjs](../scratch/band.cjs)）. 各列・各切り口で、行 $`C`$ に上がることと帯の条件は一致した（約 95 万個）。

**系 10.192**. (1) (I-c-eq$`^+`$) では $`r \le t^\ast`$ で、$`\kappa_0, \dots, \kappa_{t^\ast}`$ は帯にあり、$`P(\kappa_{t^\ast})`$ は無いか帯より下にある。(2) (II-c$`^+`$) で $`\mathrm{row}\,x \ge D`$ なら $`r \ge t^\ast + 1`$ である。(3) $`C = \omega^J`$（$`D = 0`$）なら、$`\kappa_{t^\ast}`$ の値は 1 である。

証明. $`\kappa_0, \dots, \kappa_{t^\ast - 1}`$ は行 $`C`$ に上がるので、補題 10.191 から $`\kappa_0, \dots, \kappa_{t^\ast}`$ は帯にある。$`\kappa_{t^\ast}`$ は切り口 $`C`$ で最上で $`\mathrm{row}\,\kappa_{t^\ast} \lt C`$ だから補題の仮定を満たし、上がらないので $`P(\kappa_{t^\ast})`$ は無いか帯より下にあり、$`j \gt t^\ast`$ の $`\kappa_j`$ は帯より下にある。(1) $`x`$ は行 $`C`$ に上がるので $`\kappa_r = P(x^-)`$ は帯にあり、$`r \le t^\ast`$ である。(2) $`x`$ は上がらないので $`P(x) = \kappa_r`$ は帯より下にあり、$`r \gt t^\ast`$ である。(3) $`D = 0`$ なら帯より下の行は無いので、$`\kappa_{t^\ast}`$ には親が無く、値は 1 である。∎

系 10.192 は、§5.4 の数値で (I-c-eq$`^+`$) に $`r \le t^\ast`$ だけが、(II-c$`^+`$) に $`r \gt t^\ast`$ だけが現れたことを説明する。幅 2 の組はどれも $`C = \omega`$ で、錨 $`\kappa_{t^\ast} = (0,0)`$ の値は 1 だった。

## 6. 残り

(A) の葉は (NCF) に帰着し、(NCF) は、帰納法の仮定を (NCF$`^+`$) に強めたうえで、平らな鎖の値の主張 (G) の残りの部分に帰着した（定理 10.183、補題 10.184、10.186、10.189、定理 10.188、10.190）。残りは次の二つである。

- (I-c-eq$`^+`$) で $`p \le r - 2`$ のとき. $`p \lt m \le r - 2`$ で $`v(\kappa_m^+) \ge v(x)`$、$`v(P(x)) \ge 2`$ なら $`v(\kappa_p^+) \ge v(x)`$。
- (II-c$`^+`$) で. $`p \lt m \lt t^\ast`$ で $`v(\kappa_m^+) \ge v(x)`$、$`v(P(x)) \ge 2`$ なら $`v(\kappa_p^+) \ge v(x)`$。

数値では、これらが実際に問われる形（平らな鎖のうち $`P(y)`$ と錨の間に二つ以上の節点がある形、または $`v(P(x)) \ge 2`$ の形）が現れない。次は、それが現れないことを行の公式から示すか、現れたときの値を鎖の値の差 $`v(\kappa_m^+) = v(\kappa_m) - v(\kappa_{m+1})`$ から評価する。

数値の手がかり.

- 長めの列（乱数 6 組、長さ 8–17、値の上限 6–100）と値の大きい列（乱数 6 組、40000 個ずつ、値の上限 150–1000）でも、(G) の残りが問われる組は現れなかった。(FL) の幅は 1 か 2 で、幅 2 の組（132 個）はどれも $`C = \omega`$、錨が $`(0,0)`$（値 1）だった（[scratch/fl2.cjs](../scratch/fl2.cjs)）。
- $`y`$ を外して、行 $`C`$ に上がった $`x`$（$`P(x^-) = \kappa_r`$）と、$`\kappa_r`$ に至る鎖 $`\kappa_0 \to \dots \to \kappa_r`$（$`\kappa_0, \dots, \kappa_{r-1}`$ がどれも行 $`C`$ に上がり、$`\mathrm{col}\,\kappa_r \lt \mathrm{col}\,\kappa_0 \lt \mathrm{col}\,x`$）だけを仮定すると、$`v(\kappa_m^+) \ge v(x)`$ は $`m = r - 1`$ でも外れる（[scratch/chainv.cjs](../scratch/chainv.cjs)、例: $`z = (1,4,10,13,16,9)`$、$`x = (5,1)`$、鎖 $`(4,0) \to (3,0) \to (2,0) \to (1,0)`$ で $`v((3,1)) = 3 \lt v(x) = 5`$）。よって (G) は、$`y^-`$ の矢が列 $`\mathrm{col}\,x`$ を跳び越えて $`\kappa_0`$ に着くことを使って示す必要がある。
- 交差する組では、$`v(P(x)) \ge 2`$ ならいつも $`v(y) \gt v(x)`$ だった（146 組。$`v(y) \lt v(x)`$ は 3 組で、どれも $`v(P(x)) = 1`$、[scratch/xyv.cjs](../scratch/xyv.cjs)）。(NCF$`^+`$) にこれを加えた形が帰納法で閉じるかは未確認である。
- 幅 2 の例で錨 $`(0,0)`$ を値 $`\alpha \ge 2`$ の帯の根に置き換えた形を考えると、新しい値 $`v(\kappa_0^+) = 2`$、$`v(\kappa_1^+) = 12`$、$`v(x) = 9`$ は変わらず、$`P(x)`$ が値 $`\alpha`$ の錨になり、$`\alpha \ge 2`$ なら (FL) が外れる。このとき組 $`(x^-, y^-)`$ の (NCF$`^+`$) は成り立つので、(G) は (NCF$`^+`$) だけからは出ない。帯の根 $`\rho`$ について「帯の木で行 $`C`$ に上がった節点 $`u`$ は $`v(u^+) \gt v(\rho)`$」も偽である（[scratch/br.cjs](../scratch/br.cjs)、例: $`z = (1,32,70,134,72,128,26)`$、$`C = 2`$、$`(2,2)`$ の値 7、帯の根 $`(1,1)`$ の値 31）。

## 7. 一般の列での反例

値の大きい乱数の列を変異させる探索（[scratch/evo.cjs](../scratch/evo.cjs)）で、(NCF) の反例が見つかった（1101 列、[scratch/ncfcex.txt](../scratch/ncfcex.txt)）。

例: $`z = (1,21,84,204,628,790,789,687,594,698,549,813,509)`$。切り口 3 で $`x = (9,2)`$（値 41）、$`y = (12,3)`$（値 128）は最上で、$`P(x) = (1,1)`$（値 20）、$`P(y) = (3,3)`$（値 14）、列は $`1 \lt 3 \lt 9 \lt 12`$ と交差する。$`P((3,3)) = (0,0)`$ なので、$`P(x)`$ は $`P(y)`$ の先祖でない。これは (II-c$`^+`$) の形で、$`\pi(y) = (3,2)`$、$`\kappa = ((3,2), (2,2), (1,1), (0,0))`$、$`t^\ast = 1`$、$`r = 2`$、$`p = 0`$ で、(G) の不等式 $`v(\kappa_0^+) \ge v(x)`$ は $`14 \lt 41`$ で外れ、(FL) の $`v(\kappa_0^+) \gt v(P(x))`$ も $`14 \lt 20`$ で外れる。一つ下の組 $`(x, y^-) = ((9,2), (12,2))`$ は切り口 2 で (NCF$`^+`$) を満たす。同じ列の切り口 $`\omega`$ の組 $`((9,\omega), (12,\omega))`$ なども外れる。

よって (NCF) は一般の合法な列では偽で、§4–§5 の組の帰納法は、一般の山の性質だけでは (G) で止まるしかない。(G) には標準形であることを使う必要がある。

同じ 1101 列で、28-fj の (U) も外れる（$`\Lambda = \mathrm{row}\,\ell^+`$ の形で 912 個、補題 10.170 で使う形 $`\ell = \pi(u)`$、$`\Lambda = \mathrm{row}\,u`$、列を $`(i, \mathrm{col}\,u)`$ に限った形でも 7076 個、[scratch/ucheckJ.cjs](../scratch/ucheckJ.cjs)）。一方 (FJ) は外れない（約 147 万個、[scratch/ncupfj.cjs](../scratch/ncupfj.cjs)）。(U) の反例 $`\nu`$ では $`\mathrm{N}(\nu^+)`$ が平らでない（例: $`\nu = (5,\omega)`$、$`P(\nu) = (1,\omega)`$、$`\mathrm{N}(\nu^+) = (1, \omega)`$ の行は $`\omega \ne \omega + 1`$）。補題 10.170 で (FJ) の「$`\mathrm{N}(n)`$ は平ら」を落としたので、(U) は一般の列では強すぎる。

(FJ) が要るのは標準形の $`M(t)`$ についてだけである（26-jp 補題 10.140）。標準形の標本では (NCF) は外れない（d5・d6・幅優先 3000 個、W$`_2`$ の前置 10728 列で交差する組 1041 個。どれも精密な形と $`v(P(y)) \ge v(x)`$ を満たす）。よって道は二つある。

1. (NCF) または (U) を標準形の列について、展開での不変量として示す（22-ncinv の (NC$`_\le`$) と同じ道筋）。
2. 平らさを残した形の (U) を述べ、一般の列で成り立つかを調べて、10.172 の最小反例の議論をやり直す。

## 8. 箱の父の上界 (HB$`_U`$)

§7 の反例の列で (U) が外れる $`\nu`$ を調べると、7076 個すべてで $`\mathrm{row}\,P(\nu)^+ \ge \Lambda`$ だった（[scratch/ucheckH.cjs](../scratch/ucheckH.cjs)）。(U) を次の形に弱める。記号は 28-fj §0 のとおり（$`u = (j, U)`$、$`p = \pi(u) = (i, \beta)`$、箱は列 $`(i, j)`$、行 $`(\beta, U)`$）。

> (HB$`_U`$) 箱の節点 $`n`$ の父 $`q = \pi(n)`$ の列が $`i`$ より小さければ、$`q^+`$ は無いか、$`\mathrm{row}\,q^+ \ge U`$ である。

(HB) は $`\mathrm{row}\,q^+ \ge \mathrm{row}\,n`$ を与える。(HB$`_U`$) はこれを $`U`$ まで強めたもので、$`p`$ 自身の (HB) $`\mathrm{row}\,p^+ \ge U`$ と同じ形である。

**補題 10.193**. (HB$`_U`$) から (FJ) が出る。

証明. (FJ) の反例の箱の節点 $`n = (c, \rho)`$ では、$`\mathrm{N}(n)`$ の行が $`\rho`$ で列が $`i`$ より小さい。$`\mathrm{row}\,\pi(n) \le \mathrm{row}\,n^- \lt \rho`$ なので $`\mathrm{N}(n) = \pi(n)^+`$ で、$`q = \pi(n)`$ の列は $`i`$ より小さく、$`\mathrm{row}\,q^+ = \rho \lt U`$ となって (HB$`_U`$) に反する。∎

数値（[scratch/hbu.cjs](../scratch/hbu.cjs)）. §7 の 1101 列と乱数 3000 列で、列が $`i`$ より小さい父 $`q`$ を持つ箱の節点 $`n`$ を数えた。$`v(q) \ge 2`$ のもの 7076 個は、どれも次を満たした。

```math
\mathrm{row}\,q = \beta, \qquad P(q) = P(p).
```

そのうえ $`\mathrm{row}\,n^- = \beta`$ だった。変異探索で見つけた別の二つの族（6851 列、[scratch/ncfcex2.txt](../scratch/ncfcex2.txt)）では、この形の 380173 個のうち 139382 個で $`\mathrm{row}\,n^- \gt \beta`$ だったが、上の式はどれも成り立った。

よって $`\mathrm{row}\,q^+ = \mathrm{B}(\beta, \mathrm{row}\,P(p)) = \mathrm{row}\,p^+ \ge U`$ である。$`v(q) = 1`$ のもの 36 個では $`q^+`$ が無い。平らな (U)（$`\mathrm{row}\,P(\nu)^+ = \mathrm{row}\,\nu^+`$ を足した形、これは (FJ) と同じ）と (HB$`_U`$) の反例を狙う変異探索（[scratch/evoU.cjs](../scratch/evoU.cjs)、[scratch/evoH.cjs](../scratch/evoH.cjs)、合わせて約 17 万歩）でも反例は無かった。

この形は (NCF) が外れる形そのものである。$`n^-`$ と、錐の道で列 $`c`$ を跳び越える辺 $`g \to h`$ は切り口 $`\beta`$ で最上で、$`P(n^-) = q`$ と $`h`$ は交差する。(NCF) は $`q`$ が $`h`$ の真の先祖、つまり $`q = P^m(p)`$（$`m \ge 1`$）を求めるが、実際には $`q`$ は $`p`$ と同じ行にあって $`P`$ を共有する兄弟である。(NCF) の代わりに次の形を立てる。

> (NCF$`^\flat`$) $`x`$、$`y`$ が共通の切り口で最上で、$`\mathrm{col}\,P(x) \lt \mathrm{col}\,P(y) \lt \mathrm{col}\,x \lt \mathrm{col}\,y`$、$`v(P(y)) \ge 2`$、$`v(P(x)) \ge 2`$ なら、$`P(x)`$ は $`P(y)`$ の真の先祖であるか、$`P(P(x))`$ が $`P(y)`$ の P の道の上にある。

数値（[scratch/ncfb.cjs](../scratch/ncfb.cjs)）. §7 の 1101 列で、交差する組のうち $`v(P(x)) \ge 2`$ のものは、先祖 12407 組、兄弟（$`P(P(x))`$ が $`P(y)`$ の P の道の上）22281 組で、外れは無かった。乱数の列では外れは $`v(P(x)) = 1`$ の 3 組だけである（$`P(P(x))`$ が無い）。別の二つの族（ncfcex2.txt のうち列の長さが 60 以下の 3774 列）でも、先祖 37162 組、兄弟 279748 組で外れは無く、(FJ) も約 1030 万個で外れなかった。

**補題 10.194**. (NCF$`^\flat`$) を、切り口 $`\beta`$ で、$`y`$ が錐の道の節点の組についてだけ仮定する。このとき (HB$`_U`$) が成り立つ。よって補題 10.193 から (FJ) が成り立つ。

証明. 28-fj 補題 10.170 の証明のとおり、節点 $`(j, \beta)`$ から $`p`$ への P の道があり、$`j \in \Gamma_p`$ である。$`(j, \beta)`$ から $`p`$ への錐の道は行 $`\beta`$ にとどまり、列は $`\Gamma_p \cup \{i\}`$ に入る（30-ncf の定理 10.183 の証明）。錐の道の節点は切り口 $`\beta`$ で最上で、P の先の値は 2 以上である（$`p^+`$ がある）。

$`u`$ の箱の節点について、（列、行）の辞書式順序で帰納法を使う。箱の節点 $`n = (c, \rho)`$ の父 $`q = \pi(n) = P(n^-)`$ の列が $`i`$ より小さく、$`v(q) \ge 2`$ とする。(HB) から $`\mathrm{row}\,q^+ \ge \rho \gt \beta`$ である。$`T(n^-)`$ の上で $`q`$ より前の節点 $`\kappa`$ は $`v(\kappa) \ge v(n^-)`$ を満たすので、28-fj §4 (i) から $`q`$ は $`\kappa`$ の P の先祖である。

まず次を示す。

(♯) $`\mathrm{row}\,q \le \beta`$ で $`\mathrm{row}\,P(q) \le \mathrm{row}\,P(p)`$ なら、$`\mathrm{row}\,q^+ \ge U`$ である。

実際、補題 10.182（$`\nu`$ を $`q`$、$`\ell`$ を $`p`$ として）の仮定 $`\mathrm{row}\,q \le \beta \lt \mathrm{row}\,q^+`$ が成り立つので、$`\mathrm{row}\,q^+ \ge \mathrm{row}\,p^+ \ge U`$ である。$`q`$ が $`p`$ の真の先祖なら、$`P(q)`$ は $`P(p)`$ の P の道の上にあるので、(♯) の仮定が成り立つ。

$`\{n^-\} \cup T(n^-)`$ の上で列が $`i`$ より大きい最後の節点を $`m`$ とする。$`m`$ は $`q`$ より前にあり、$`\mathrm{N}(m)`$ の列は $`i`$ 以下である。

(a) $`\mathrm{row}\,m \gt \beta`$ のとき、$`m`$ は箱の節点で、$`n`$ より前にある（$`m = n^-`$ でも列 $`c`$ の中で下にある）。$`\mathrm{N}(m)`$ の列が $`i`$ なら、列 $`i`$ の行 $`\mathrm{row}\,m \lt U`$ 以下で最も高い節点は $`p`$ なので $`\mathrm{N}(m) = p`$ で、$`p`$ は $`T(n^-)`$ の上で $`q`$ より前にあり、$`q`$ は $`p`$ の真の先祖である。(♯) から主張が出る。$`\mathrm{N}(m)`$ の列が $`i`$ より小さいとする。$`\mathrm{N}(m) = \pi(m)^+`$（平ら）なら、帰納法の仮定から $`\mathrm{row}\,\pi(m)^+ \ge U \gt \mathrm{row}\,m`$ となり、平らであることに反する。よって $`\mathrm{N}(m) = \pi(m)`$ である。$`\pi(m) = q`$ なら帰納法の仮定から $`\mathrm{row}\,q^+ \ge U`$ である。そうでなければ $`v(\pi(m)) \ge v(n^-) \ge 2`$ で、帰納法の仮定から $`\mathrm{row}\,\pi(m)^+ \ge U`$ であり、$`q`$ は $`\pi(m)`$ の真の先祖である。$`\mathrm{row}\,q \le \mathrm{row}\,\pi(m) \le \mathrm{row}\,m \lt \rho \le \mathrm{row}\,q^+`$、$`\mathrm{row}\,P(q) \le \mathrm{row}\,P(\pi(m))`$ なので、補題 10.182 から $`\mathrm{row}\,q^+ \ge \mathrm{row}\,\pi(m)^+ \ge U`$ である。

(b) $`\mathrm{row}\,m \le \beta`$ のとき、$`\{n^-\} \cup T(n^-)`$ の上で行が $`\beta`$ 以下の最初の節点を $`m'`$ とする。$`m'`$ は $`m`$ と同じか前にあり、列は $`i`$ より大きい。$`m'`$ は切り口 $`\beta`$ で最上である。実際、$`m' = n^-`$ なら $`\mathrm{row}\,n = \rho \gt \beta`$ で、そうでなければ直前の節点 $`m''`$ の行は $`\beta`$ より大きく、$`m' = \mathrm{N}(m'')`$ は列 $`\mathrm{col}\,m'`$ の行 $`\mathrm{row}\,m''`$ 以下で最も高い節点なので、$`m'^+`$（$`v(m') \ge v(n^-) \ge 2`$ からある）の行は $`\mathrm{row}\,m'' \gt \beta`$ より大きい。$`q`$ は $`m'`$ の P の先祖である。$`m'`$ から $`q`$ への P の道の節点はどれも切り口 $`\beta`$ で最上である（(F1)）。この道の上で列が $`i`$ より大きい最後の節点を $`w`$ とする。

- $`P(w)`$ の列が $`i`$ なら、$`P(w)`$ は列 $`i`$ の切り口 $`\beta`$ で最上の節点、つまり $`p`$ で、$`q`$ は $`p`$ の真の先祖である。(♯) から主張が出る。
- $`P(w)`$ の列が $`i`$ より小さいとする。$`\mathrm{col}\,w \in \Gamma_p`$ なら、$`w`$ はその列の行 $`\beta`$ の節点で、$`P(w)`$ は錐の道の上にあって列が $`i`$ 以上となり、矛盾する。よって $`\mathrm{col}\,w \in (i, j)`$ は $`\Gamma_p`$ に入らず、錐の道に $`\mathrm{col}\,h' \lt \mathrm{col}\,w \lt \mathrm{col}\,g'`$ となる辺 $`g' \to h' = P(g')`$ がある（$`\mathrm{col}\,h' \ge i`$）。$`x = w`$、$`y = g'`$、切り口 $`\beta`$ として (NCF$`^\flat`$) を使う（$`P(w)`$ は $`q`$ か P を持つので $`v(P(w)) \ge 2`$）。$`P(w)`$ と $`P(P(w))`$ の列は $`i`$ より小さいので、錐の道の部分と $`p`$ には入らない。よって $`P(w) = P^k(p)`$ か $`P(P(w)) = P^k(p)`$（$`k \ge 1`$）である。前者なら $`q`$ は $`P(w)`$ の P の道の上にあるので $`p`$ の真の先祖で、(♯) から主張が出る。後者で $`q \ne P(w)`$ なら、$`q`$ は $`P(P(w))`$ の P の道の上にあるので同様である。後者で $`q = P(w)`$ なら、$`\mathrm{row}\,q \le \mathrm{row}\,w \le \beta`$、$`P(q) = P^k(p)`$ から $`\mathrm{row}\,P(q) \le \mathrm{row}\,P(p)`$ で、(♯) から主張が出る。∎

28-fj 補題 10.161 の (i) と同じく、帰納法で残るのは行 $`\beta`$ 以下で列 $`i`$ を越える段だけで、そこを (NCF$`^\flat`$) が受け持つ。### 8.1 (NCF$`^\flat`$) の帰納法

§4 の帰納法を、帰納法の仮定を (NCF$`^\flat`$) にして組み直す。

**補題 10.195**. 補題 10.184 で閉じた場合 (I-a)、(I-b)、(II-a)、(II-b)、(II-c) の $`\mathrm{N}(y) = \pi(y)`$ の場合と、補題 10.186 の $`\mathrm{col}\,\pi(y) \ge \mathrm{col}\,x`$ の場合では、小さい組の (NCF$`^\flat`$) から組 $`(x, y)`$ の (NCF$`^\flat`$) が出る。(I-c-lt) と補題 10.186 の $`\mathrm{N}(y) = \pi(y)`$ の場合では、帰納法の仮定が兄弟の形のとき $`\mathrm{N}(x) = \pi(x)`$ なら閉じ、$`\mathrm{N}(x) = \pi(x)^+`$（平ら）が残る。

証明. 帰納法の仮定を使う組 $`(x', y')`$ の $`v(P(x'))`$ は 2 以上である。$`(w_j, y)`$ では $`w_{j+1}`$ は $`P(x)`$ と同じか前にあり、$`(x, \cdot)`$ では $`P(x)`$ そのものである。$`(x^-, \cdot)`$ では、$`v(\pi(x)) = 1`$ なら $`\mathrm{N}(x) = \pi(x)`$ に P が無く $`P(x) = \pi(x)`$ となって $`v(P(x)) \ge 2`$ に反する。

帰納法の仮定の結論が先祖の形なら、10.184、10.186 の証明がそのまま通る。兄弟の形のときを見る。

- (I-a). 組 $`(w_j, y)`$ から $`w_{j+2} = P(w_{j+1})`$ が $`P(y)`$ の P の道の上にある。$`P(x) = w_{j+1}`$ なら兄弟の形である。$`P(x) = w_k`$（$`k \ge j + 2`$）なら $`P(x)`$ は $`P(y)`$ の P の道の上にあり、列が $`b`$ より小さいので真の先祖である。
- (II-a) と、10.186 の $`\mathrm{col}\,\pi(y) \gt \mathrm{col}\,x`$ の場合. 組 $`(x, w_j)`$ から $`P(P(x))`$ は $`w_{j+1}`$ の P の道の上にあり、列が $`\mathrm{col}\,P(x) \lt b`$ より小さいので、その道で $`P(y)`$ より後にある。よって兄弟の形である。
- (II-c) の $`\mathrm{N}(y) = \pi(y)`$ の場合. 組 $`(x, y^-)`$ から $`P(P(x))`$ は $`\pi(y)`$ の P の道の上にあり、同じく $`P(y)`$ より後にある。
- (I-c-lt) と 10.186 の $`\mathrm{N}(y) = \pi(y)`$ の場合. $`P(\pi(x))`$ は $`P(y)`$ の P の道の上にある（10.186 では $`P(\pi(x)) = \kappa_{r'}`$ で、$`\mathrm{col}\,\kappa_{r'} \lt \mathrm{col}\,\pi(x) \lt b`$ から $`r' \gt s`$）。よって $`P(\pi(x))`$ は切り口 $`C`$ で最上である。$`\pi(x)`$ も最上なら $`\mathrm{N}(x) = \pi(x)`$ で、$`P(x) = \pi(x)`$ なら兄弟の形、そうでなければ $`P(x)`$ は $`P(\pi(x))`$ の P の道の上にあって真の先祖である。$`\mathrm{row}\,\pi(x)^+ = C`$ なら $`\mathrm{N}(x) = \pi(x)^+`$ で、ここが残る。∎

数値（[scratch/ncfbcase.cjs](../scratch/ncfbcase.cjs)、§7 と §8 の反例の族 7952 列のうち列の長さが 60 以下のもの）. $`v(P(x)) \ge 2`$ の組を場合で分けると、兄弟の形は (I-a) 191、(I-c-eq) 245775、(II-a) 194、(II-c) の $`\pi(y)`$ 45365、(II-c$`^+`$) 9389 組、先祖の形は (I-a) 39245、(I-b) 7436、(I-c-eq) 2556、(II-c) の $`\pi(y)`$ 320、(II-c$`^+`$) 12 組で、(I-c-lt) は現れなかった。兄弟の形が生まれるのは (I-c-eq) と (II-c$`^+`$) で、ほかの場合はそれを受け継ぐだけである。

よって (NCF$`^\flat`$) で残るのは、(I-c-eq$`^+`$)、(II-c$`^+`$) と、上の平らな場合である。これらを §5 の平らな鎖 $`S`$ で調べ直すことが次の段階である。

## 9. (FJ) も一般の列では偽

§7、§8 の反例の族の列 $`z`$ を、値 $`k`$ の節点の上に載せた列

```math
z' = (1, k, z_1 + k - 1, z_2 + k - 1, \dots)
```

を作ると、$`z`$ の $`(0,0)`$（値 1）の役を $`(1,0)`$（値 $`k`$）が担う。§8 の兄弟の形 $`P(P(x)) = (0,0)`$ は、$`z'`$ では値 $`k \ge 2`$ の節点になる。$`k \in \{2,3,5,10,40\}`$ で 3000 列を作って調べた（[scratch/ncfshift.txt](../scratch/ncfshift.txt)）。

例: $`z' = (1,5,20,146,286,772,825,602,716,543,99,483,520,344)`$。$`u = (7, \omega \cdot 2)`$ の父は $`p = (4, \omega)`$（値 2、$`p^+ = (4, \omega^2)`$）で、箱は列 5、6、行 $`(\omega, \omega \cdot 2)`$ である。箱の節点 $`n = (6, \omega + 1)`$（値 9）の父は $`q = (2, \omega)`$（値 7）で、$`q^+ = (2, \omega + 1)`$ なので $`\mathrm{N}(n) = (2, \omega + 1)`$ は平らで、列 $`2 \lt 4`$ にある。よって (FJ) が $`v(p) = 2`$ で外れ、(HB$`_U`$)（$`\mathrm{row}\,q^+ = \omega + 1 \lt U`$）も外れる。(NCF$`^\flat`$) も外れる。例えば切り口 $`\omega`$ で $`x = (6, \omega)`$（値 16）、$`y = (7, \omega)`$、$`P(x) = (2, \omega)`$、$`P(y) = (4, \omega)`$ で、$`P(P(x)) = (1, \omega)`$ は $`P(y)`$ の P の道 $`(4, \omega) \to (0, 0)`$ に無い。

3000 列全体では、(FJ) は $`v(p) \ge 2`$ で 2667 個、$`v(p) = 1`$ で 927389 個外れた（[scratch/ncupfj.cjs](../scratch/ncupfj.cjs)、列の長さが 400 を超える 310 列は除く）。

よって (FJ) は一般の合法な列の性質ではない。28-fj から 30-ncf まで、(FJ) を一般の山の性質から出そうとした道（(U)、(S)、(NCF)、(HB$`_U`$)、(NCF$`^\flat`$)）はどれも閉じない。補題 10.193、10.194、10.195 は含意としては正しいが、仮定が一般には成り立たない。(FJ) を使うのは標準形の $`M(t)`$ だけ（26-jp 補題 10.140）なので、(FJ) か、それを出す (NCF) を、標準形であることを使って示す必要がある。標準形の標本では (NCF) は外れない（§7）。

この「ずらし」は、標準形の列では起こらないと期待される。標準形の列では、値 1 の根 $`(0,0)`$ の上の構造が、値 2 以上の節点の上にそのまま写ることはない（列の頭が種 $`(1, K+3)`$ の展開で決まる）。これを (NCF) の展開での不変量として示すのが次の段階である。

続き: [31-nctop.md](31-nctop.md) で、(FJ) は 22-ncinv の (NC$`_{\mathrm{top}}`$) を $`t = a{\uparrow}x`$ の最後の列で使った場合そのものであることを示した（補題 10.196）。(A) と (B) の残りの葉は、標準形の列についての一つの主張にまとまる。
