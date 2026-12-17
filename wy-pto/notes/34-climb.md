# 34. 列 $`c`$ を登る $`t`$ の列と、兄弟の鎖の値の条件

日付: 2026-12-16。33-ns2.md の続き（33-ns2 の数式が多くなったので分けた）。記号は 33-ns2 §8–§11 のとおりとする。とくに、$`s'`$ の最後の列は $`d_0, \dots, d_m`$、$`t = s'|_f + (v')`$ の最後の列は $`e_0, e_1, \dots`$、頂上 $`u'`$ の父の列が $`c`$、J の場合の $`\chi = (X, \mu)`$、$`\kappa`$、$`\xi`$、$`\Delta = v(\xi) - v((X, \kappa))`$、$`\zeta = \xi^{+(\mu - \kappa)}`$ である。

## 1. 登りは列 $`c`$ の行を一つずつ通る

**補題 10.248**（はみ出さない）. 節点 $`y`$ に $`y^+`$ があり、$`\mathrm{row}\,y \le r \lt \mathrm{row}\,y^+`$ なら、$`r \lt \mathrm{B}(r, \mathrm{row}\,y) \le \mathrm{row}\,y^+`$ である。

証明. $`J_y = \mathrm{jump}(\mathrm{row}\,P(y), \mathrm{row}\,y)`$ とすると $`\mathrm{row}\,y^+ = \mathrm{row}\,y{\restriction_{\ge J_y}} + \omega^{J_y}`$ である。$`J_y = 0`$ なら $`r = \mathrm{row}\,y`$ で、どちらも $`r + 1`$ である。$`J_y \ge 1`$ なら、32-essind の補題 10.212 の証明のとおり $`r`$ は $`\mathrm{row}\,y`$ と指数 $`J_y`$ 以上で一致するので、$`r`$ と $`\mathrm{row}\,y`$ が違う最も高い指数は $`J_y`$ より小さく、$`j' = \mathrm{jump}(\mathrm{row}\,y, r) \le J_y`$ である。よって $`\mathrm{B}(r, \mathrm{row}\,y) = r{\restriction_{\ge j'}} + \omega^{j'} \le r{\restriction_{\ge J_y}} + \omega^{J_y} = \mathrm{row}\,y^+`$ である。∎

**補題 10.249**（登りは行をちょうど通る）. 33-ns2 の補題 10.232 の場面で、$`j \ge i_1`$ の $`e_j`$ について $`\mathrm{row}\,y \le \mathrm{row}\,e_j \lt \mathrm{row}\,y^+`$ となる列 $`c`$ の節点 $`y`$ があり、頂上 $`u'`$ の行が $`\mathrm{row}\,y^+`$ 以上なら、$`t`$ の最後の列には行がちょうど $`\mathrm{row}\,y^+`$ の節点があり、その父は $`y`$ である。

証明. 行が $`[\mathrm{row}\,y, \mathrm{row}\,y^+)`$ にある間は $`\mathrm{N}_c`$ は $`y`$ なので、補題 10.232 から次の節点の父は $`y`$ で、行は補題 10.248 から真に増えて $`\mathrm{row}\,y^+`$ 以下である。行は真に増え、$`\mathrm{row}\,u' \ge \mathrm{row}\,y^+`$ なので、区間を出るときの行はちょうど $`\mathrm{row}\,y^+`$ である。∎

よって登りが行 $`r_0`$ から行 $`r_1`$ まで進むとき、列 $`c`$ の行が $`r_0`$ より大きく $`r_1`$ 以下の節点はどれも、$`t`$ の最後の列のある節点と同じ行をもち、そのすぐ下の列 $`c`$ の節点はどれも父として使われる。

## 2. J の場合の数値

[scratch/use.cjs](../scratch/use.cjs) で、J の場合で $`\chi = \eta^-`$ の組（d6 で 18、w2all で 16、rand-p4c で 73）を調べた。どれでも次が成り立った。

- (U1) $`t`$ の最後の列に、行が $`\mathrm{row}\,d_\kappa`$ で $`P`$ が $`\xi`$ の節点がある。
- (U2) 列 $`c`$ の $`\xi`$ から $`n`$ までの節点は、どれも $`t`$ の最後の列のある節点の父である。

(U1) の節点が $`i_1`$ 以上なら、その父は列 $`c`$ にあって $`\xi = \mathrm{N}_c(\mathrm{row}\,d_\kappa)`$ となり、(M1′) の行の条件が出る。(U2) は、登りが $`\xi`$ の行から $`\alpha`$ を越えるまで進めば補題 10.249 から出る。

**(M2′) は一般の形では成り立たない**（[scratch/m2gen.cjs](../scratch/m2gen.cjs)）. すべての頂上でない節点 $`\chi`$ と、$`\chi \to \mathrm{N}(\chi)`$ が跳び越すすべての列 $`a`$ のうち、(M1′) と $`P(\xi) = P((X, \kappa))`$ が成り立つものについて、兄弟の鎖が $`\chi`$ まで続くかを調べた。d5 で 1059 のうち 133、rand-p4c の先頭 400 本で 8613 のうち 439 で切れた。例えば $`s = (1,4,19,75,155)`$、$`\chi = (4,4)`$、$`a = 3`$ では $`\kappa = 2`$、$`\xi = (3,2)`$、$`\Delta = 41 - 24 = 17`$ で、$`v((3,4)) = 17 \le \Delta`$ なので鎖は $`(4,3) \sim (3,3)`$ の次で切れる。よって (M2′) は、列 $`c`$ が $`t`$ の頂上の父の列であることを使って示す必要がある。

## 3. (M2′) に要る前提

[scratch/mall.cjs](../scratch/mall.cjs) で、(NC$`_{\mathrm{low}}^{H}`$) の前提（$`\rho_0`$ がある）を満たし、$`T(d_{h-1})`$ が列 $`c`$ を跳び越すすべての組（(ESS) でない組と $`\gamma = \beta'`$ の組も含む）で、33-ns2 §10 の兄弟の鎖が $`\chi`$ まで続いて $`n`$ に着くかを数えた。組の種類は 32-essind の分類（a は $`h \lt m`$、b は (ESS) でない $`h = m`$、c と nodm が (ESS)）である。

| 組 | d6 | w2all | rand-p4c |
| --- | --- | --- | --- |
| c と nodm、$`\gamma \lt \beta'`$ | 26 のうち切れる 0 | 16 のうち 0 | 73 のうち 0 |
| c と nodm、$`\gamma = \beta'`$ | 18 のうち 2 | 420 のうち 63 | 922 のうち 259 |
| b、$`\gamma \lt \beta'`$ | 15 のうち 0 | 19 のうち 0 | 200 のうち 0 |
| a、$`\gamma \lt \beta'`$ | 272 のうち 25 | 48 のうち 0 | 971 のうち 69 |

よって (M2′) の証明には、$`\gamma \lt \beta'`$（$`t`$ の登りが列 $`c`$ の行 $`\gamma`$ を越えて続くこと）と、$`\eta`$ が頂上であることの両方を使う必要がある。$`\gamma = \beta'`$ の組は $`(c, \gamma) = \pi(u')`$ で済むので、鎖が切れても困らない。

目標の形は次である。

> (M2″) (ESS) の J の場合で鎖が段 $`i`$ で切れる（$`v(\xi^{+(i+1)}) \le \Delta`$、$`i + 1 \le \mu - \kappa`$）なら、$`\beta' \le \gamma`$ である。

**鎖が切れる組**（[scratch/brk.cjs](../scratch/brk.cjs)、$`\chi = \eta^-`$）. 例えば $`s' = (1,4,23,80,379,553,581)`$、$`v' = 241`$（nodm 型、$`\gamma = \beta' = \omega^2`$、$`c = 3`$）では、$`\kappa = 1`$、$`\xi = (3, 1)`$、$`\Delta = 57 - 28 = 29`$ で、$`d_2 \sim (3, 2)`$ のあと $`v((3, 3)) = 22 \le \Delta`$ なので鎖は切れる。そのあと $`s'`$ の列は、行 $`\omega + 1`$ から先で列 3 と行も父も値も同じになり（$`(6, 4), (6, 5), (6, 6)`$ と $`(3, 5), (3, 6), (3, 7)`$）、列 3 の頂上は $`(3, 7) = (c, \gamma)`$ である。しかし「切れたあと $`s'`$ の列が列 $`c`$ と同じになる」「列 $`c`$ の頂上の行が $`\gamma`$」はどちらも一般には成り立たない（w2all の切れる 244 組のうち、同じになるのは 50、頂上の行が $`\gamma`$ より大きいのは 51）。一方、切れるすべての組（d6 で 23、w2all で 244、rand-p4c で 394。$`\gamma \lt \beta'`$ の a 類も含む）で $`(c, \gamma)`$ はあった。よって $`(c, \gamma)`$ ができる仕組みは兄弟の鎖だけではない。

(ESS) で鎖が切れる組は、どれも $`\gamma = \beta'`$ だった（d6 で 2、w2all で 63、rand-p4c で 259。$`\gamma \gt \beta'`$ の (ESS) の J の場合は無い）。よって (M2′) は (M2″) と同じで、次の形に言いかえられる：(ESS) の J の場合で鎖が切れるなら、$`t`$ の登りは父 $`(c, \gamma)`$ でちょうど終わる。

**(U1) の節点**（[scratch/u1.cjs](../scratch/u1.cjs)）. $`\gamma \lt \beta'`$ の J の場合のすべて（d6 で 18、w2all で 16、rand-p4c で 73、$`\chi = \eta^-`$）で、(U1) の節点 $`e_j`$ は、$`\{d_\kappa\} \cup T(d_\kappa)`$ の上で $`\xi`$ のすぐ前の節点 $`w`$（$`\mathrm{N}(w) = \xi`$）の兄弟だった。$`w = d_\kappa`$（このとき $`j = \kappa`$、$`v(e_\kappa) \gt v(d_\kappa)`$）が d6 で 13、rand-p4c で 70 で、ほかは $`w = \mathrm{N}(d_\kappa)`$ で、$`v(e_j)`$ と $`v(w)`$ の大小は組によって違う（等しい組では、$`t`$ の列は $`e_j`$ から上が $`w`$ の列と行も父も値も同じになる）。$`e_\kappa \sim d_\kappa`$ のとき、二つの列は $`\kappa`$ で兄弟で、$`v(e_\kappa) \gt v(\xi) \ge v(d_\kappa)`$ なので、$`t`$ の列は列 $`c`$ を登り、$`s'`$ の列は列 $`c`$ を差 $`\Delta`$ で写す。

## 4. V の場合の境目

補題 10.244 から、$`s'`$ の最後の列で $`\mathcal{S}_c`$ に入る段は下に閉じている。そこで $`d_i \in \mathcal{S}_c \Leftrightarrow i \lt \iota`$ となる境目 $`\iota`$ を考える。J の場合は $`\iota = \kappa`$ である（33-ns2 系 10.246）。V の場合、$`T(\eta^-)`$ が列 $`c`$ を通る節点 $`p`$ は $`P(\eta^-)`$ より前にあって $`v(p) \ge v(\eta^-)`$ なので、$`\eta^- \notin \mathcal{S}_c`$、つまり $`\iota \le m - 1`$ である。

数値（[scratch/vi.cjs](../scratch/vi.cjs)、V の場合で $`J \ge 1`$）. ほとんどの組で $`\iota = m - 1`$ だった（d6 の nodm 型 136 のうち 129、w2all の c 型 45 のすべて、rand-p4d の 110 のすべて）。残り（d6 の 7 組と、w2all の nodm 型の一部）は $`\iota = m - 2, m - 3`$ で、どの組でも $`T(d_\iota)`$ が列 $`c`$ を通る節点は $`p`$ そのものだった。$`\iota = m - 1`$ のとき、$`d_{m-2} \in \mathcal{S}_c`$ なので $`\mathcal{A}(d_{m-2})`$ は列 $`c`$ の節点を含み、$`\mathrm{N}(\eta^-) = P(d_{m-2})`$ ならその節点は $`p`$ で、$`p`$ は $`T(\eta^-)`$ の上で $`p`$ より前のどの節点よりも値が小さい。(V$`^\ast`$) が要るのは $`p`$ より後の節点の値なので、これだけでは足りない。

## 5. $`(c, \gamma)`$ のすぐ下の節点

(NC$`_{\mathrm{low}}^{H}`$) の前提を満たす組（32-essind の分類 a、b、c、nodm のどれでもよい）で、$`\eta = d_h`$、$`\tau = \pi(\eta)`$、$`\alpha = \mathrm{row}\,d_{h-1}`$、$`J = \mathrm{jump}(\mathrm{row}\,\tau, \alpha)`$、$`L = \alpha{\restriction_{\ge J}}`$、$`\gamma = L + \omega^J`$ とする。列 $`c`$ の、行が $`\gamma`$ より小さい最も高い節点を $`y`$ と書く（$`(c, 0)`$ の行は 0 なので $`y`$ はある）。

**命題 10.250**. $`\gamma \le \beta'`$ で、次の二つが成り立てば、$`y^+ = (c, \gamma)`$ である。

- (Y1) $`\mathrm{row}\,y \ge L`$。
- (Y2) $`\mathrm{row}\,P(y) \ge L`$。

証明. 列 $`c`$ には行 $`\beta' \ge \gamma`$ の節点 $`\pi(u')`$ があるので、$`y`$ は列 $`c`$ の頂上でなく、$`y^+`$ がある。$`y`$ は行が $`\gamma`$ より小さい最も高い節点なので、$`\mathrm{row}\,y^+ \ge \gamma`$ である。一方、$`\mathrm{row}\,P(y) \le \mathrm{row}\,y`$ で、どちらも $`L`$ 以上 $`\gamma = L + \omega^J`$ 未満なので、指数 $`J`$ 以上で $`L`$ と一致する。よって $`j = \mathrm{jump}(\mathrm{row}\,P(y), \mathrm{row}\,y) \le J`$ で、$`\mathrm{row}\,y^+ = \mathrm{B}(\mathrm{row}\,y, \mathrm{row}\,P(y)) = \mathrm{row}\,y{\restriction_{\ge j}} + \omega^j \le L + \omega^J = \gamma`$ である。∎

$`T(y)`$ が $`\tau`$ を通り、$`v(y) \gt v(\tau)`$ なら、$`P(y)`$ は $`T(y)`$ の上で $`\tau`$ と同じか前にあるので、$`\mathrm{row}\,P(y) \ge \mathrm{row}\,\tau \ge L`$ となり (Y2) が出る。

数値（[scratch/y12.cjs](../scratch/y12.cjs)）. (NC$`_{\mathrm{low}}^{H}`$) の前提を満たし $`\gamma \le \beta'`$ のすべての組（V の場合も J の場合も、(ESS) でない組も）で、(Y1)、(Y2) と「$`T(y)`$ が $`\tau`$ を通る」が成り立った。d6 で 1688、w2all で 96120、rand-p4c で 5703 の組である（rand-p4c は標準形とは限らない合法な列）。$`v(y) \gt v(\tau)`$ は (ESS) の組ではすべてで成り立ち、a 類と b 類の一部（w2all で 90、rand-p4c で 85）で外れた。$`\gamma \gt \beta'`$ の組（rand-p4c の a 類で 11）では、どれも $`(c, \gamma)`$ は無かった。

よって予想 10.219 は、(Y1) と (Y2)（あるいは「$`T(y)`$ が $`\tau`$ を通る」と $`v(y) \gt v(\tau)`$）に帰着する。これは $`n`$ や兄弟の鎖を使わず、V の場合と J の場合を分けない。

**系 10.251**（V の場合）. (ESS) の組で $`\gamma \le \beta'`$、$`T(\eta^-)`$ が列 $`c`$ を節点 $`p`$ で通るとする。

1. (Y1) が成り立つ。
2. nodm 型なら (Y2) も成り立ち、$`(c, \gamma)`$ がある。
3. c 型でも、$`p = y`$（列 $`c`$ に行が $`\mathrm{row}\,p`$ より大きく $`\gamma`$ より小さい節点が無い）なら $`(c, \gamma)`$ がある。

証明. $`P(\eta^-) = \tau`$ の列は $`c`$ より小さいので、$`p`$ は $`T(\eta^-)`$ の上で $`\tau`$ より前にある。行は $`T`$ の上で増えないので $`L \le \mathrm{row}\,\tau \le \mathrm{row}\,p \le \alpha \lt \gamma`$ で、$`y`$ は $`p`$ と同じか上にあるので $`\mathrm{row}\,y \ge L`$ である。また $`v(p) \ge v(\eta^-) \gt v(\tau)`$ で、$`T(p)`$ は $`T(\eta^-)`$ の $`p`$ 以後の部分なので $`\tau`$ を通る。2. nodm 型では $`v(\tau) = v(\eta^-) - 1 = 1`$（補題 10.229）で $`\tau`$ は頂上である。$`p`$ から $`y`$ までの列 $`c`$ の節点は $`y`$ より下なので頂上でなく、33-ns2 の補題 10.225 をくり返すと $`T(y)`$ は $`\tau`$ を通る。$`y^+`$ があるので $`v(y) \ge 2 \gt v(\tau)`$ で、(Y2) が出る。命題 10.250 から $`(c, \gamma)`$ がある。3. $`p = y`$ なら $`v(y) = v(p) \gt v(\tau)`$ で、$`T(y) \ni \tau`$ から (Y2) が出る。∎

系 10.251 の 2 は、33-ns2 の系 10.226 による nodm 型の V の場合の証明を、$`n`$ を使わずに言いなおしたものである。

## 6. (ESS) の言いかえと、J の場合の新しい葉

§5 の記号を使う。$`\eta = d_m`$ が頂上の組（$`h = m`$）を考える。

**補題 10.252**. $`h = m`$ の組で、次の三つは同値である。

1. (ESS)（$`s'`$ を 1 下げると行 $`\gamma`$ の節点が消える）。
2. $`\tau`$ が頂上か、$`\mathrm{row}\,\tau^+ \gt \gamma`$ である。つまり $`\mathrm{N}(\eta) = \tau`$（$`\mathrm{N}(\eta)`$ は平らでない）。
3. $`T(\tau)`$ の上の $`\tau`$ より後の節点 $`w`$ で $`\mathrm{row}\,w \ge L`$ のものは、どれも $`v(w) \ge v(\tau)`$ を満たす。

証明. 補題 10.230 を $`\delta = 1`$ で使うと、$`i_0 = m`$（$`\eta`$ だけが値 1）で、$`i \lt m`$ について $`d^{\downarrow}_i \sim d_i`$、$`v(d^{\downarrow}_i) = v(d_i) - 1`$ である。補題 10.229 の証明と同じく $`v(\eta) = 1`$ から $`v(\tau) = v(\eta^-) - 1`$ である。

$`v(\tau) = 1`$ のとき. $`v(d^{\downarrow}_{m-1}) = 1`$ なので $`d^{\downarrow}_m`$ は無く (ESS) が成り立つ。$`\tau`$ は頂上で、3 は値が 1 以上なので成り立つ。

$`v(\tau) \ge 2`$ のとき. $`d^{\downarrow}_{m-1}`$ は $`\eta^-`$ と行も父も同じなので、$`T(d^{\downarrow}_{m-1})`$ は $`T(\eta^-)`$ と同じ節点を通る。$`\tau`$ より前の節点の値は $`v(\eta^-)`$ 以上で、$`v(\tau)`$ は $`v(d^{\downarrow}_{m-1}) = v(\tau)`$ より小さくないので、$`P(d^{\downarrow}_{m-1})`$ は $`\tau`$ より後の、値が $`v(\tau)`$ より小さい最初の節点、つまり $`P(\tau)`$ である。よって $`\mathrm{row}\,d^{\downarrow}_m = \mathrm{B}(\alpha, \mathrm{row}\,P(\tau))`$ である。$`q' \le q \le r`$ なら $`\mathrm{jump}(q', r) \ge \mathrm{jump}(q, r)`$ なので、$`\mathrm{jump}(\mathrm{row}\,P(\tau), \alpha) \ge J`$ で、等号は $`\mathrm{row}\,P(\tau) \ge L`$ と同値である。等号なら $`\mathrm{row}\,d^{\downarrow}_m = \gamma`$、そうでなければ $`\mathrm{row}\,d^{\downarrow}_m \gt \gamma`$ である。$`\mathrm{row}\,\tau`$ は $`\alpha`$ と指数 $`J`$ 以上で一致するので、同じ計算で $`\mathrm{row}\,\tau^+ = \mathrm{B}(\mathrm{row}\,\tau, \mathrm{row}\,P(\tau))`$ も、$`\mathrm{row}\,P(\tau) \ge L`$ なら $`\gamma`$、そうでなければ $`\gamma`$ より大きい。よって 1、2 はどちらも $`\mathrm{row}\,P(\tau) \lt L`$ と同値である。3 も、$`T`$ の上で行は増えないので、$`\mathrm{row}\,P(\tau) \lt L`$ と同値である。∎

**系 10.253**. (ESS) の組で $`T(y)`$ が $`\tau`$ を通るとき、(Y2) は「$`P(y)`$ が $`T(y)`$ の上で $`\tau`$ と同じか前にある」と同値である。

証明. $`P(y)`$ が $`\tau`$ より後なら、$`\tau`$ までの節点の値は $`v(y)`$ 以上なので $`v(\tau) \ge v(y)`$ で、$`P(y)`$ は $`T(\tau)`$ の上で値が $`v(\tau)`$ より小さい節点と同じか後にある。補題 10.252 の 3 から $`\mathrm{row}\,P(y) \lt L`$ である。逆は $`\mathrm{row}\,P(y) \ge \mathrm{row}\,\tau \ge L`$ から出る。∎

**命題 10.254**（J の場合）. (ESS) の組の J の場合で $`\gamma \le \beta'`$ とし、$`n = \mathrm{N}_c(\alpha)`$、$`\chi`$ を $`T(\eta^-)`$ の上で列が $`c`$ より大きい最後の節点とする。次の三つが成り立てば、$`n^+ = (c, \gamma)`$ である。

- (J1) $`\mathrm{row}\,n = \alpha`$。
- (Z) $`P(n)`$ は $`T(\eta^-)`$ の上の、$`\tau`$ と同じか前の節点である。
- (Pl) $`\mathrm{N}(\chi)`$ は最初の平ら区間にない（$`\mathrm{jump}(\mathrm{row}\,\mathrm{N}(\chi), \alpha) \ge J`$）。

証明. 列 $`c`$ には行 $`\beta' \ge \gamma \gt \alpha`$ の節点があるので $`n`$ は頂上でない。(Z) から $`\mathrm{row}\,\tau \le \mathrm{row}\,P(n) \le \alpha`$ で、$`\mathrm{jump}(\mathrm{row}\,P(n), \alpha) \le \mathrm{jump}(\mathrm{row}\,\tau, \alpha) = J`$ である。$`\mathrm{col}\,P(n) \lt c`$ で、J の場合 $`T(\eta^-)`$ の列 $`c`$ 未満の節点は $`\mathrm{N}(\chi)`$ と同じか後にあるので、$`\mathrm{row}\,P(n) \le \mathrm{row}\,\mathrm{N}(\chi)`$ で、(Pl) から $`\mathrm{jump}(\mathrm{row}\,P(n), \alpha) \ge J`$ である。よって $`\mathrm{jump}(\mathrm{row}\,P(n), \mathrm{row}\,n) = J`$（(J1)）で、$`\mathrm{row}\,n^+ = \mathrm{B}(\alpha, \mathrm{row}\,P(n)) = \gamma`$ である。∎

命題 10.254 は系 10.240 の葉 (M0)、(M1′)、(M2′) を (J1)、(Z) に置きかえる。

数値（[scratch/zz.cjs](../scratch/zz.cjs)）. (ESS) で $`\gamma \lt \beta'`$ の組では、V の場合も J の場合も、$`y = n`$ で、$`P(n)`$ は $`T(\eta^-)`$ の上の $`\tau`$ と同じか前の節点だった（d6 の c 型と nodm 型で 181、w2all で 3376、rand-p4c で 326）。J の場合はどれも $`P(n) \ne \tau`$ だった。(J1)、(Pl) は 33-ns2 の数値（[scratch/i0b.cjs](../scratch/i0b.cjs)、[scratch/pl.cjs](../scratch/pl.cjs)）で、すべての J の場合に成り立っている。

**一般の山での比較**（[scratch/gnc.cjs](../scratch/gnc.cjs)、[scratch/y1gen.cjs](../scratch/y1gen.cjs)、[scratch/vgen.cjs](../scratch/vgen.cjs)）. $`t`$ を使わず、任意の頂上でない節点 $`x`$ と $`\tau = P(x)`$、$`\gamma = \mathrm{row}\,x^+`$、$`\mathrm{col}\,\tau \lt a \lt \mathrm{col}\,x`$ で頂上の行が $`\gamma`$ 以上の列 $`a`$ をとる。

- $`T(x)`$ が $`\tau`$ より前に列 $`a`$ を通るなら、いつも $`(a, \gamma)`$ があった（d5 で 17422、rand-p4c で 3927）。ただし $`P(y_a)`$ が $`T(x)`$ の上にない組や、$`v(y_a) \le v(\tau)`$ の組もある（d5 で 10。例えば $`s = (1,3,9,21,36)`$、$`x = (4,2)`$、$`a = 3`$ で $`L = 0`$）。
- $`T(x)`$ が列 $`a`$ を跳び越すと、$`(a, \gamma)`$ が無い組がある（d5 で 71、d6 の (NC$`_{\mathrm{low}}^{H}`$) の形の組でも 10。例えば $`s = (1,5,28,169,1075,7105)`$、$`x = (5,23)`$、$`a = 4`$：列 4 は行 $`\omega^2 + 2`$ から $`\omega^3`$ へ跳ぶ）。この例では、どの $`v'`$ でも $`\pi(u')`$ が列 4 で行 $`\gamma = \omega^2 + \omega`$ 以上になることは無い（[scratch/cof.cjs](../scratch/cof.cjs)）。よって J の場合の (Y2) は、$`c`$ が $`t`$ の頂上の父の列であること（$`\gamma \le \beta'`$）を使わないと示せない。
- (Y1) は、$`\rho_0`$ のある組では d5、d6、w2all、rand-p4c のすべてで成り立った。$`\rho_0`$ を使わない形では rand-p4c で 2 組外れた。

[scratch/esc.cjs](../scratch/esc.cjs) では、$`\gamma \le \beta'`$ の組ではいつも $`\pi(u')`$ が $`y`$ より上にあり（つまり $`t`$ の登りは父 $`y`$ を通って $`\mathrm{row}\,y^+`$ に着き、その先へ進む）、$`\gamma \gt \beta'`$ の組（rand-p4c で 11）ではいつも $`\pi(u') = y`$ で $`y`$ は列 $`c`$ の頂上だった。

## 7. 登りの値の消費

**補題 10.255**（父 $`\zeta`$ での歩数）. $`t`$ の登り（補題 10.232）が列 $`c`$ の頂上でない節点 $`\zeta`$ の行にちょうど着いたとする（$`t`$ の最後の列の節点 $`e`$ で $`\mathrm{row}\,e = \mathrm{row}\,\zeta`$、$`e`$ は頂上でない）。$`j = \mathrm{jump}(\mathrm{row}\,P(\zeta), \mathrm{row}\,\zeta)`$ とすると、$`e`$ の上の $`j + 1`$ 個の節点の父は $`\zeta`$ で、その行は順に $`\mathrm{row}\,\zeta{\restriction_{\ge k}} + \omega^k`$（$`k = 0, \ldots, j`$）、最後の行は $`\mathrm{row}\,\zeta^+`$ である（途中で頂上に着けばそこで終わる）。よって $`e^{+(j+1)}`$ があれば $`v(e^{+(j+1)}) = v(e) - (j + 1)\,v(\zeta)`$ である。

証明. $`\mathrm{N}_c`$ の行が $`\mathrm{row}\,\zeta`$ のうちは父は $`\zeta`$ である（補題 10.232）。$`r = \mathrm{row}\,\zeta{\restriction_{\ge k}} + \omega^k`$ と $`\mathrm{row}\,\zeta`$ は指数 $`k`$ で初めて違うので $`\mathrm{jump}(\mathrm{row}\,\zeta, r) = k + 1`$ で、$`\mathrm{B}(r, \mathrm{row}\,\zeta) = \mathrm{row}\,\zeta{\restriction_{\ge k+1}} + \omega^{k+1}`$ である（$`k = 0`$ の前の一歩は $`\mathrm{B}(\mathrm{row}\,\zeta, \mathrm{row}\,\zeta) = \mathrm{row}\,\zeta + 1`$）。$`\mathrm{row}\,\zeta^+ = \mathrm{row}\,\zeta{\restriction_{\ge j}} + \omega^j`$ なので、$`k \lt j`$ の行は $`\mathrm{row}\,\zeta`$ と $`\mathrm{row}\,\zeta^+`$ の間にあり、列 $`c`$ のその間には節点が無いので $`\mathrm{N}_c`$ は $`\zeta`$ のままである。各歩で $`P(\cdot) = \zeta`$ なので値は $`v(\zeta)`$ ずつ減る。∎

**補題 10.256**（最初の $`c`$ の父）. 補題 10.230 の記号で $`1 \le i_0`$ とする。$`v(e_{i_0 - 1}) \lt v(P(d_{i_0 - 1}))`$ で、$`\pi(e_{i_0}) = P(e_{i_0 - 1})`$ は $`\mathcal{A}(d_{i_0 - 1})`$ の、$`P(d_{i_0 - 1})`$ より後の節点である。

証明. $`v(e_{i_0 - 1}) = v(d_{i_0 - 1}) - \delta`$ で、$`v(d_{i_0}) \le \delta`$、$`v(d_{i_0}) = v(d_{i_0 - 1}) - v(P(d_{i_0 - 1}))`$ なので、$`v(e_{i_0 - 1}) \lt v(P(d_{i_0 - 1}))`$ である。$`T(e_{i_0 - 1})`$ は $`T(d_{i_0 - 1})`$ と同じ節点を通り、$`P(d_{i_0 - 1})`$ までの節点の値は $`v(e_{i_0 - 1})`$ より大きいので、$`P(e_{i_0 - 1})`$ はそれより後で、値の最小を更新する節点、つまり $`\mathcal{A}(d_{i_0 - 1})`$ の元である。∎

J の場合（33-ns2 の数値では最初の $`c`$ の父は $`\pi(e_{i_0})`$）、補題 10.256 から $`T(d_{i_0 - 1})`$ は $`P(d_{i_0 - 1})`$ より後で列 $`c`$ を通る。よって §6 の一般の山の V の場合の形は、$`x = d_{i_0 - 1}`$ にはそのままは使えない。

## 8. 帯から出る $`\tau`$ と列の登り

この節では $`J`$、$`L`$、$`\gamma = L + \omega^J`$ を固定し、$`\tau`$ を $`\mathrm{row}\,\tau \in [L, \gamma)`$ の節点で、次を満たすものとする。

- (Esc) $`\tau`$ は頂上か、$`\mathrm{row}\,\tau^+ \gt \gamma`$ である。

補題 10.252 から、(ESS) の組の $`\tau = P(\eta^-)`$ は (Esc) を満たす。頂上でない節点 $`w \ne \tau`$ で、$`T(w)`$ が $`\tau`$ を通り、$`P(w)`$ が $`T(w)`$ の上で $`\tau`$ と同じか前にあるもの全体を $`\mathcal{K}`$ と書く。$`T`$ の上で行は増えないので、$`w \in \mathcal{K}`$ なら $`\mathrm{row}\,P(w) \ge \mathrm{row}\,\tau \ge L`$ である。

**補題 10.257**（帯から出る節点）. $`w`$ は頂上でなく、$`T(w)`$ は $`\tau`$ を通り、$`\mathrm{row}\,w \in [L, \gamma)`$ とする。

1. $`w \in \mathcal{K}`$ なら $`\mathrm{row}\,w^+ \le \gamma`$ である。
2. $`w \notin \mathcal{K}`$ なら $`v(w) \le v(\tau)`$、$`\mathrm{row}\,P(w) \lt L`$ で、$`\mathrm{row}\,w^+ \gt \gamma`$ である。

証明. 区間 $`[L, \gamma)`$ の二つの行 $`q \le r`$ は指数 $`J`$ 以上で一致するので $`\mathrm{jump}(q, r) \le J`$ で、$`q \lt L \le r \lt \gamma`$ なら $`\mathrm{jump}(q, r) \gt J`$ である。$`r \in [L, \gamma)`$ では $`r{\restriction_{\ge J}} = L`$ なので、$`j \le J`$ なら $`\mathrm{B}`$ の値 $`r{\restriction_{\ge j}} + \omega^j`$ は $`\gamma`$ 以下で、$`j \gt J`$ なら $`L{\restriction_{\ge j}} + \omega^j \gt \gamma`$ である。

1. $`\mathrm{row}\,P(w) \in [L, \mathrm{row}\,w]`$ なので $`\mathrm{row}\,w^+ = \mathrm{B}(\mathrm{row}\,w, \mathrm{row}\,P(w)) \le \gamma`$ である。
2. $`T(w)`$ の上で $`\tau`$ までの節点の値は $`v(w)`$ 以上なので $`v(\tau) \ge v(w) \ge 2`$ で、$`\tau`$ は頂上でなく、(Esc) から $`\mathrm{row}\,\tau^+ \gt \gamma`$、上の計算から $`\mathrm{row}\,P(\tau) \lt L`$ である。$`P(w)`$ は $`\tau`$ より後の、値が $`v(w) \le v(\tau)`$ より小さい最初の節点なので、$`P(\tau)`$ と同じか後にあり、$`\mathrm{row}\,P(w) \le \mathrm{row}\,P(\tau) \lt L`$ である。よって $`\mathrm{row}\,w^+ \gt \gamma`$ である。∎

**補題 10.258**（$`\tau`$ を通り続ける）. $`w \in \mathcal{K}`$、$`\mathrm{row}\,w \in [L, \gamma)`$、$`\mathrm{row}\,w^+ \lt \gamma`$ なら、$`T(w^+)`$ は $`\tau`$ を通る。

証明. $`\mathrm{col}\,w`$ についての帰納法。$`q = P(w)`$ とする。(HB) から $`\mathrm{N}(w^+)`$ は $`q`$ か、$`q^+`$ があってその行が $`\mathrm{row}\,w^+`$ に等しいときの $`q^+`$ である。$`\mathrm{N}(w^+) = q`$ なら、$`q`$ は $`T(w)`$ の上で $`\tau`$ と同じか前にあるので $`T(w^+)`$ は $`\tau`$ を通る。$`\mathrm{N}(w^+) = q^+`$ とする。$`q = \tau`$ なら $`\mathrm{row}\,\tau^+ = \mathrm{row}\,w^+ \lt \gamma`$ で (Esc) に反するので、$`q`$ は $`\tau`$ より前にあり、$`T(q)`$ は $`\tau`$ を通り、$`\mathrm{row}\,q \in [\mathrm{row}\,\tau, \mathrm{row}\,w] \subset [L, \gamma)`$ である。$`q \notin \mathcal{K}`$ なら補題 10.257 の 2 から $`\mathrm{row}\,q^+ \gt \gamma`$ で、$`\mathrm{row}\,q^+ = \mathrm{row}\,w^+ \lt \gamma`$ に反する。よって $`q \in \mathcal{K}`$ で、$`\mathrm{col}\,q \lt \mathrm{col}\,w`$ なので帰納法の仮定から $`T(q^+)`$ は $`\tau`$ を通り、$`T(w^+)`$ も通る。∎

**命題 10.259**（列の登り）. 列 $`a`$ に $`z_0 \in \mathcal{K}`$（$`\mathrm{row}\,z_0 \in [L, \gamma)`$）と行 $`\gamma`$ 以上の節点があるとし、$`y`$ を列 $`a`$ の行が $`\gamma`$ より小さい最も高い節点とする。このとき $`T(y)`$ は $`\tau`$ を通り、次の三つは同値である：$`(a, \gamma)`$ がある、$`y \in \mathcal{K}`$、(Y2)。さらに $`v(y) \gt v(\tau)`$ ならこれらが成り立ち、$`(a, \gamma) = y^+`$ である。

証明. $`z_{i+1} = z_i^+`$ とし、$`z_r = y`$ とする。$`i \lt r`$ について、$`T(z_i)`$ が $`\tau`$ を通り $`z_i \in \mathcal{K}`$ であることを $`i`$ の帰納法で示す。$`T(z_i)`$ が $`\tau`$ を通るとき、$`z_i \notin \mathcal{K}`$ なら補題 10.257 の 2 から $`\mathrm{row}\,z_{i+1} \gt \gamma`$ で、$`i + 1 \le r`$ に反する。よって $`z_i \in \mathcal{K}`$ で、補題 10.258 から $`T(z_{i+1})`$ は $`\tau`$ を通る。$`y`$ の上に行 $`\gamma`$ 以上の節点があるので $`y`$ は頂上でない。補題 10.257 から、$`y \in \mathcal{K}`$ なら $`\gamma \le \mathrm{row}\,y^+ \le \gamma`$、そうでなければ $`\mathrm{row}\,y^+ \gt \gamma`$ で列 $`a`$ に行 $`\gamma`$ の節点は無い。(Y2) との同値は系 10.253 と同じである。$`v(y) \gt v(\tau)`$ なら $`P(y)`$ は $`\tau`$ と同じか前にある。∎

**系 10.260**（V の場合）. (ESS) の組で $`\gamma \le \beta'`$、$`T(\eta^-)`$ が列 $`c`$ を節点 $`p`$ で通るとする。次の (Yv) が成り立てば $`(c, \gamma)`$ がある。

- (Yv) $`v(y) \gt v(\tau)`$、つまり $`v(y) \ge v(\eta^-)`$。

$`y = p`$ なら (Yv) は成り立つ。

証明. $`p`$ は $`T(\eta^-)`$ の上で $`\tau`$ より前にあるので $`v(p) \ge v(\eta^-) \gt v(\tau)`$（補題 10.229）で、$`P(p)`$ は $`\tau`$ と同じか前にあり、$`p \in \mathcal{K}`$、$`\mathrm{row}\,p \in [\mathrm{row}\,\tau, \alpha] \subset [L, \gamma)`$ である。列 $`c`$ には行 $`\beta' \ge \gamma`$ の節点がある。命題 10.259 を $`a = c`$、$`z_0 = p`$ で使う。∎

nodm 型では $`v(\tau) = 1`$ なので (Yv) は自動的に成り立ち、系 10.260 は系 10.226 と系 10.251 の 2 を含む。c 型の V の場合の葉は (Hd)（あるいは (V1)、(V3)）から (Yv) 一つになった。(V1)、(V3) からは $`y = n = p`$ が出るので、(Yv) はそれより弱い。

**系 10.261**（J の場合）. (ESS) の組の J の場合で $`\gamma \le \beta'`$ とし、(J1) と (Z)（命題 10.254）が成り立つとする。(Yv) か (Pl) が成り立てば $`(c, \gamma)`$ がある。

証明. (Z) から $`T(n)`$ は $`P(n)`$ を通り、その後は $`T(\eta^-)`$ と同じ節点を通るので $`\tau`$ を通り、$`n \in \mathcal{K}`$ である。(J1) から $`\mathrm{row}\,n = \alpha \in [L, \gamma)`$ である。(Yv) なら命題 10.259、(Pl) なら命題 10.254 による。∎

系 10.260、10.261 をまとめると、(ESS) の組で $`\gamma \le \beta'`$ なら、次の二つから $`(c, \gamma)`$ が出る（命題 10.259）。

- (Z′) 列 $`c`$ に、$`\mathcal{K}`$ の節点で行が $`[L, \gamma)`$ にあるものがある。
- (Yv) $`v(y) \gt v(\tau)`$。

V の場合 (Z′) は $`p`$ で成り立つ。J の場合は (J1) と (Z) から $`n`$ で成り立つ。(Y1)（§5）は (Z′) から出る。

数値（[scratch/vge.cjs](../scratch/vge.cjs)）. $`t`$ を使わない一般の形で、$`x`$ の $`\tau = P(x)`$ が $`\gamma = \mathrm{row}\,x^+`$ について (Esc) を満たし、$`T(x)`$ が $`\tau`$ より前に列 $`a`$ を通り、列 $`a`$ の頂上が $`\gamma`$ 以上の組では、列 $`a`$ の通る節点から $`y`$ までのすべての節点で $`v(z) \gt v(\tau)`$ が成り立ち、いつも $`(a, \gamma)`$ があった（d5 で 13636、d6 で 14830、rand-p4c で 2464）。(Esc) を満たさない組では $`v(y) \le v(\tau)`$ の組があり（d5 で 10、d6 で 38）、そのときも $`(a, \gamma)`$ はあったが、$`P(y)`$ は $`\tau`$ より後だった。

**帯の入口**（[scratch/zk.cjs](../scratch/zk.cjs)）. 列 $`c`$ の行が $`[L, \gamma)`$ にある節点のうち最も低いものを $`z_L`$ とする。(ESS) の組のすべて（d6 で 494、w2all で 19655、rand-p4c で 2145。$`\gamma = \beta'`$ の組も含む）で、$`z_L`$ はあり、$`z_L \in \mathcal{K}`$ だった。よって (Z′) は次の (ZL) に置きかえられる。

- (ZL) $`z_L`$ があり、$`z_L \in \mathcal{K}`$ である。

$`\mathrm{row}\,z_L^- \lt L \le \mathrm{row}\,z_L`$ なので $`\mathrm{row}\,\pi(z_L) \le \mathrm{row}\,z_L^- \lt L`$ である。$`T(z_L)`$ が行 $`L`$ 以上の $`\tau`$ を通るには、$`\mathrm{N}(z_L)`$ の行が $`L`$ 以上、つまり $`\mathrm{N}(z_L) = \pi(z_L)^+`$ で $`\mathrm{row}\,\pi(z_L)^+ = \mathrm{row}\,z_L`$（$`\mathrm{N}(z_L)`$ が平ら）でなければならない。よって (ZL) は「列 $`c`$ は帯に平らな辺で入り、その平らな辺をたどる $`T(z_L)`$ が $`\tau`$ に着き、$`P(z_L)`$ が $`\tau`$ までに来る」という主張である。最初の $`c`$ の父 $`\xi_0`$（補題 10.256）は帯より下のことが多く（d6 の c 型の J の場合はすべて）、$`\mathcal{K}`$ に入らないこともある。

## 9. (Yv) は一般の山の性質ではない

§8 の (Esc) の場面で、$`x`$ を頂上でない節点、$`\tau = P(x)`$、$`\gamma = \mathrm{row}\,x^+`$ とし、$`T(x)`$ が $`\tau`$ より前に列 $`a`$ の節点 $`p`$ を通り、列 $`a`$ の頂上の行が $`\gamma`$ 以上とする。$`v(p) \ge v(x) \gt v(\tau)`$ なので $`p \in \mathcal{K}`$ である。命題 10.259 から、$`(a, \gamma)`$ があることは $`y_a \in \mathcal{K}`$（$`y_a`$ は列 $`a`$ の行が $`\gamma`$ より小さい最も高い節点）と同じである。

**数値**（[scratch/kgen.cjs](../scratch/kgen.cjs)）. 帯 $`[L, \gamma)`$ に $`\mathcal{K}`$ の節点を持ち、頂上の行が $`\gamma`$ 以上の列 $`a`$ について $`(a, \gamma)`$ があるかを調べた。

| 標本 | $`\mathcal{K}`$ の節点が $`T(x)`$ の上にある | そうでない |
| --- | --- | --- |
| d5 | 13636 組、外れなし | 35614 組、133 で外れる |
| w2all | 39795 組、5 で外れる | 796332 組、435 で外れる |
| rand20k | 6670 組、外れなし | 58707 組、33 で外れる |

w2all で $`T(x)`$ の上にあっても外れる例は $`s = (1,4,20,122,872,7040,62497)`$、$`x = (6, 40)`$（行 $`\omega^2 + \omega \cdot 2 + 1`$、値 3）、$`x^+`$ は頂上、$`\tau = (3, 15)`$（行 $`\omega^2 + \omega \cdot 2`$、値 2）、$`\gamma = \omega^2 + \omega \cdot 3`$ である。$`T(x)`$ は $`(5, 31), (4, 23), \tau`$ と進む。$`p = (5, 31)`$ の $`P(p) = (4, 23)`$ は $`p`$ と行が指数 0 で一致する段にあるので、$`p^+ = (5, 32)`$ の行は $`\omega^2 + \omega \cdot 2 + 2 \lt \gamma`$ で、値は $`6 - 4 = 2 = v(\tau)`$ である。よって $`p^+ \notin \mathcal{K}`$ で、列 5 は $`\gamma`$ を跳び越す。この $`s`$ を $`s'`$ とすると、どの $`v'`$ でも $`\gamma \lt \mathrm{row}\,u'`$ と $`\mathrm{col}\,\tau \lt c`$ が同時には成り立たないので（[scratch/onesp.cjs](../scratch/onesp.cjs)）、(NC$`_{\mathrm{low}}^{H}`$) の組にはならない。よって (Yv) を示すには、$`c`$ が $`t`$ の頂上の父の列であることを使う必要がある。

**(ESS) の組の V の場合**（[scratch/essv.cjs](../scratch/essv.cjs)、[scratch/essvj.cjs](../scratch/essvj.cjs)）. c 型の V の場合（d6 で 3、w2all で 536、rand-p4c で 2）はすべて $`y = p`$ だった。うち $`J \ge 1`$ は d6 で 3、w2all で 78、rand-p4c で 2 である。$`T(\eta^-)`$ の上の、列 $`c`$ 以外の列（頂上の行が $`\gamma`$ 以上のもの）もすべて $`\gamma`$ を通った。nodm 型では $`y \ne p`$ の組がある（rand-p4c で 355）が、nodm 型は系 10.226 で済んでいる。

$`J \ge 1`$ なら、31-nctop の補題 10.208 から $`y = p`$ は 33-ns2 の (V$`^\ast`$) と同じである。$`T(\eta^-)`$ の上で $`p`$ の直前の節点を $`\varpi`$ とすると、$`\mathrm{N}(\varpi) = p`$ なので、$`p`$ が最初でない平ら区間の頭であること（33-ns2 の (Hd)）は「列 $`c`$ には、行が $`\varpi`$ と指数 $`J - 1`$ 以上で一致し $`\mathrm{row}\,\varpi`$ 以下の節点が無い」と同じである。よって c 型の V の場合の葉は、(Yv) の形にしても (Hd) の形にしても、列 $`c`$ が行の区間を跳び越すという非交差の主張であり、(Hd) より簡単にはならなかった。

**試したが使えなかった形.**

- (VV)「$`T(\eta^-)`$ の $`\tau`$ より前のどの節点 $`w`$ も、$`w^+`$ があればその行は $`\gamma`$」は、c 型の V の場合でも外れる（rand-p4c の $`s' = (1,5,23,120,614,2658)`$、$`v' = 2517`$、$`c = 3`$。$`w = (4, 7)`$ の $`w^+`$ の行は $`\omega + 3 \lt \gamma = \omega \cdot 2`$ で、列 4 は二歩で $`\gamma`$ に着く）。
- 行 $`\gamma`$ の節点で父が $`p`$ のものがあれば、(HB) から $`\mathrm{row}\,p^+ \ge \gamma`$ である。c 型では、$`\varpi \ne \eta^-`$ なら $`\varpi`$ の列の行 $`\gamma`$ の節点の父がいつも $`p`$ だった（w2all で 493）。しかし $`\varpi`$ の列は父 $`p`$ で登って $`\mathrm{row}\,p^+`$ にちょうど着く（補題 10.248）ので、この主張は $`\mathrm{row}\,p^+ = \gamma`$ と同じで、帰着にならない。

**(Hd) の精密な形**（[scratch/hd.cjs](../scratch/hd.cjs)）. $`J \ge 1`$ とし、行 $`r`$ の指数 $`J - 1`$ の係数を $`k(r)`$ と書く（帯の行は指数 $`J`$ 以上で一致するので、平ら区間は $`k`$ が一定の区間である）。$`J \ge 1`$ の V の場合のすべて（c 型が d6 で 3、w2all で 78、rand-p4c で 2。nodm 型が d6 で 386、w2all で 14424、rand-p4c で 1148、rand-p4d-h で 1575）で、次の二分が成り立った。

1. $`\varpi`$ から $`p`$ への辺が平らでない（$`\mathrm{N}(\varpi) = \pi(\varpi) = p`$）なら、$`k(p) \lt k(\varpi)`$ で、$`p`$ は最初でない平ら区間の頭である。
2. 平らな辺（$`\mathrm{N}(\varpi) = \pi(\varpi)^+ = p`$、$`\mathrm{row}\,p = \mathrm{row}\,\varpi`$）なら、$`p`$ は頭でない。c 型ではいつも、$`p`$ は最初の平ら区間の最後の節点だった。nodm 型では、最初でない平ら区間の最後の節点の組（d6 で 8）と、最初の平ら区間の最後でない節点の組（rand-p4c で 355、rand-p4d-h で 57）もある。

1 なら補題 10.208 から、2 で $`p`$ が最後の節点なら空虚に、(V$`^\ast`$) が成り立つ。よって c 型の V の場合の葉は次の二つに分けられる。

- (D1) $`\pi(\varpi) = p`$ なら $`k(\varpi^-) \gt k(p)`$（$`\varpi = \varpi^{-+}`$ の行は $`\mathrm{row}\,p{\restriction_{\ge J-1}} + \omega^{J-1}`$）。
- (D2) $`\mathrm{N}(\varpi)`$ が平らなら、$`T(\eta^-)`$ の上で $`p`$ の次の節点の $`k`$ は $`k(p)`$ より小さい。

(D1) は一般の山では外れる（[scratch/d1gen.cjs](../scratch/d1gen.cjs)。$`T(x)`$ の上の $`\tau`$ より前の平らでない一歩で $`k`$ が下がらないものが、(Esc) で $`x^+`$ が頂上の組でも d5 で 197、rand-p4c で 134 ある）。よって (D1)、(D2) も $`t`$ と標準形を使って示す主張である。

**補題 10.262**（$`J = 1`$ で平らでない辺）. (ESS) の組の V の場合で $`\gamma \le \beta'`$、$`J = 1`$ とし、$`T(\eta^-)`$ の上で $`p`$ の直前の節点 $`\varpi`$（$`\eta^-`$ でもよい）について $`\mathrm{N}(\varpi) = \pi(\varpi) = p`$ とする。このとき $`p^+ = (c, \gamma)`$ である。

証明. $`J = 1`$ なので $`L = \alpha{\restriction_{\ge 1}}`$、$`\gamma = L + \omega`$ で、帯 $`[L, \gamma)`$ の行は $`L + n`$（$`n`$ は自然数）の形であり、$`k(L + n) = n`$ である。$`T(\eta^-)`$ の $`\tau`$ までの節点の行は $`[\mathrm{row}\,\tau, \alpha] \subset [L, \gamma)`$ にある。$`p = \pi(\varpi) = P(\varpi^-)`$ なので $`\mathrm{row}\,p \le \mathrm{row}\,\varpi^- \lt \mathrm{row}\,\varpi`$ で、$`k(p) \lt k(\varpi) \le k(\alpha)`$ である（$`T`$ の上で行は増えない）。よって $`p`$ は最初でない平ら区間の頭で、31-nctop の補題 10.208 から $`p^+`$ があればその行は $`\gamma`$ である。列 $`c`$ には行 $`\beta' \ge \gamma \gt \mathrm{row}\,p`$ の節点があるので $`p^+`$ はある。∎

$`J \ge 2`$ では、平らでない辺でも行が同じ平ら区間の中で下がることがあるので、この議論は使えない（(D1) が要る）。数値では c 型の V の場合で $`J \ge 1`$ の組はすべて $`J = 1`$ だった（d6 で 3、w2all で 78、rand-p4c で 2。nodm 型には $`J = 2, 3`$ がある）。よって c 型の V の場合で残るのは次の二つである。

- (D2$`_1`$) $`J = 1`$ で $`\mathrm{N}(\varpi)`$ が平ら（$`\mathrm{row}\,p = \mathrm{row}\,\varpi`$）なら、$`T(\eta^-)`$ の上で $`p`$ の次の節点の行は $`\mathrm{row}\,p`$ より小さい（rand-p4c の 2 組で成り立つ。このとき (V$`^\ast`$) は空虚に成り立つ）。
- $`J \ge 2`$ の場合の (V$`^\ast`$)（標本に c 型の組が無い）。

**補題 10.263**（J の場合の $`J \le 1`$）. (ESS) の組の J の場合で $`\gamma \le \beta'`$ とし、(J1)、(Z)（命題 10.254）が成り立つとする。$`J = 0`$ か、$`J = 1`$ で $`\mathrm{N}(\chi) = \pi(\chi)`$（$`\chi`$ からの辺が平らでない）なら、(Pl) が成り立ち、$`n^+ = (c, \gamma)`$ である。

証明. $`J = 0`$ なら (Pl) の $`\mathrm{jump}(\mathrm{row}\,\mathrm{N}(\chi), \alpha) \ge 0`$ は自明である。$`J = 1`$ なら $`\mathrm{row}\,\mathrm{N}(\chi) = \mathrm{row}\,\pi(\chi) \le \mathrm{row}\,\chi^- \lt \mathrm{row}\,\chi \le \alpha`$ なので $`\mathrm{row}\,\mathrm{N}(\chi) \ne \alpha`$ で、$`\mathrm{jump}(\mathrm{row}\,\mathrm{N}(\chi), \alpha) \ge 1`$ である。どちらも命題 10.254 による。∎

**数値**（[scratch/jc.cjs](../scratch/jc.cjs)）. c 型の J の場合（d6 で 17、w2all で 37）はすべて $`J \le 1`$ で、$`J = 0`$ では $`\chi`$ からの辺は平ら、$`J = 1`$ では平らでなく、(J1)、(Z)、(Pl) と $`n \sim \chi`$ はすべて成り立った。よって c 型の J の場合の葉は、補題 10.263 から (J1) と (Z) である。$`n \sim \chi`$（$`n`$ と $`\chi`$ の行と父が等しい）なら $`T(n)`$ は $`\mathrm{N}(\chi)`$ から $`T(\eta^-)`$ と同じ節点を通るので、$`v(n) \gt v(\tau)`$ と合わせて (Z) が出て、(J1) は $`\mathrm{row}\,\chi = \alpha`$ と同じになる。nodm 型の J の場合には $`J = 2, 3`$ の組があり、$`J = 1`$ で $`\chi`$ からの辺が平らな組（d6 で 4）では (Pl) が外れるが、$`(c, \gamma)`$ はある。

c 型の組はどれも $`J \le 1`$ だった（V の場合も J の場合も）。c 型（$`v(\eta^-) \ge 3`$）なら $`J \le 1`$ であることが示せれば、c 型の残りは (D2$`_1`$)（V の場合）と (J1)、(Z)（J の場合）になる。

**予想 (CJ)**（[scratch/cj.cjs](../scratch/cj.cjs)、[scratch/onesp.cjs](../scratch/onesp.cjs)）. c 型の (NC$`_{\mathrm{low}}^{H}`$) の組では $`J \le 1`$ である。

組の条件を外すと、標準形の列の最後の列の頂上 $`\eta`$ で $`v(\eta^-) \ge 3`$、$`\tau`$ が (Esc) を満たし $`J \ge 2`$ のものはある（d6 で 10、rand-p4c で 16、rand-p4d で 18。w2all には無い）。例えば $`s' = (1,5,31,235,2116)`$（$`\eta = (4, 29)`$、行 $`\omega^2 \cdot 3`$、$`J = 2`$）、$`(1,5,29,196,1558)`$、$`(1,5,14,6,24,68,202)`$ を調べると、どの $`v'`$ でも $`\gamma \lt \mathrm{row}\,u'`$ と $`\gamma \le \beta'`$ が同時には成り立たず、組にならない。(CJ) が示せれば、c 型の残りは (D2$`_1`$)（V の場合）と (J1)、(Z)（J の場合）になる。

## 10. $`s'`$ の最後の列の父と c 型の残り

**補題 10.264**（分かれ目の父）. (NC$`_{\mathrm{low}}^{H}`$) の組で $`\eta = d_m`$ が頂上なら、$`i_0 \ge 1`$ で、$`1 \le i \le i_0`$ のすべてで $`\pi(d_i)`$ の列は $`c`$ より大きい。

証明. $`v(d_0) = s'_f \gt s'_f - v' = \delta`$ なので $`i_0 \ge 1`$ である。補題 10.230 から $`P(e_{i_0 - 1})`$ は $`T(d_{i_0 - 1})`$ の上で $`P(d_{i_0 - 1}) = \pi(d_{i_0})`$ より真に後にあり、補題 10.231 から $`P(e_{i_0 - 1}) = \pi(e_{i_0})`$ の列は $`c`$ 以上である。$`T`$ の上で列は真に減るので、$`\pi(d_{i_0})`$ の列は $`c`$ より大きい。補題 10.200（父の列は列を上ると増えない）から、$`1 \le i \le i_0`$ で $`\pi(d_i)`$ の列は $`\pi(d_{i_0})`$ の列以上である。∎

例えば $`s' = (1,5,31,235,2116)`$（§9 の (CJ) の例、標準形）では、$`\eta = (4, 29)`$ の下の $`d_1, \ldots, d_{28}`$ の父はすべて列 3 にあるので、補題 10.264 から $`c = 3`$ の組は無い（$`i_0 \le m - 1`$ にすると $`\pi(d_{i_0})`$ の列が 3 になる）。$`t`$ の最後の列は $`s'`$ の最後の列を値を $`\delta`$ 減らして写すだけで、$`\delta \lt v(\eta^-)`$ では $`e_{m-1}`$ が行 $`\alpha \lt \gamma`$ の頂上になる。

数値（[scratch/dfa.cjs](../scratch/dfa.cjs)）. 補題 10.264 は d6 と rand-p4c のすべての (ESS) の組で成り立った。c 型の V の場合では $`\pi(\eta^-)`$ の列はいつも $`c`$ より大きく（$`i_0 \lt i \lt m`$ の父もすべて）、c 型の J の場合では $`\pi(\eta^-)`$ の列はいつも $`c`$ より小さかった。

**(D2$`_1`$) の起こる列**（[scratch/hdj2.cjs](../scratch/hdj2.cjs)、[tools/kk-std.cjs](../tools/kk-std.cjs)）. c 型の V の場合で $`T(\eta^-)`$ が平らな辺で列 $`c`$ に入る組は、rand-p4c の $`s' = (1,5,23,120,614,2658)`$（$`v' = 2517, 2654`$、$`c = 3`$）だけで、この $`s'`$ は標準形でない（kk-std で SEED $`= 6, 7, 8`$ のどれでも判定は ok:false）。d6、w2all の c 型の V の場合（$`J \ge 1`$ はすべて $`J = 1`$）は、どれも平らでない辺で入り、補題 10.262 で済む。上の例では $`T(\eta^-)`$ は $`(5,8) \to (4,7) \to (3,6) = p \to (2,4) \to (1,2) = \tau`$ で、行は $`\omega + 2`$、$`\omega + 2`$、$`\omega + 2`$、$`\omega + 1`$、$`\omega`$ である。$`p`$ は最初の平ら区間の最後の節点で、補題 10.208 から $`p^+ = (3, \omega \cdot 2) = (c, \gamma)`$ となる。$`t`$ の最後の列の $`e_8`$（行 $`\omega + 2`$、父 $`(3,5)`$）は $`\varpi = (4,7)`$ と兄弟である。

$`J = 1`$ で平らな辺で入る場合に要るのは、(D2$`_1`$) より弱い次の形である（補題 10.208 による）。

- (D2$`_1'`$) $`T(\eta^-)`$ の上で $`p`$ より後の、行が $`\alpha`$ の節点の値は、どれも $`v(p)`$ 以上である。

実際、平らな辺で入るなら $`\mathrm{row}\,p = \mathrm{row}\,\varpi = \alpha`$（$`J = 1`$ では最初の平ら区間の行はすべて $`\alpha`$）で、$`v(p) \ge v(\eta^-) \gt v(\tau)`$ から $`P(p)`$ は $`\tau`$ と同じか前にあり、(D2$`_1'`$) から $`\mathrm{row}\,P(p) \lt \alpha`$、$`\mathrm{jump}(\mathrm{row}\,P(p), \alpha) = 1`$、$`\mathrm{row}\,p^+ = \gamma`$ である。

よって標準形の上の c 型の残りは、(CJ)、(J1)、(Z)（J の場合）と、数値では起こらない二つの場合（V の場合の平らな入口と、J の場合の $`J = 1`$ で $`\chi`$ からの辺が平らな場合）である。

**J の場合の $`e_\kappa`$**（[scratch/ek.cjs](../scratch/ek.cjs)）. $`\gamma \lt \beta'`$、$`\chi = \eta^-`$ の J の場合で、$`e_\kappa`$ が $`d_\kappa`$ と兄弟になるのは、$`\kappa \gt i_0`$ で $`\xi = \pi(d_\kappa)`$（$`p_\kappa`$ が列 $`c`$）の組（d6 で 13、rand-p4c で 70）に限られた。w2all の c 型の $`J = 0`$ の組（16）では $`\xi`$ は $`T(d_\kappa)`$ の上の $`\pi(d_\kappa)`$ より後の節点で、$`e_\kappa`$ は $`d_\kappa`$ と兄弟でない。例えば $`s' = (1,4,19,102,598,3761,25119)`$、$`v' = 24829`$（$`c = 4`$、$`J = 0`$、$`\gamma = \omega^2 + 2`$、$`i_0 = 23`$、$`\kappa = 28`$）では、$`\xi = (4,15)`$（行 $`\omega^2`$）、$`\Delta = v(\xi) - v(d_{28}) = 12 - 9 = 3`$、$`n = \xi^+ = (4,16)`$、$`v(n) = 6 \gt \Delta`$ で、$`\eta^- = d_{29}`$ は $`n`$ の兄弟である。$`t`$ の最後の列は段 23 から父 $`(4,14)`$ で列 4 を登り、$`e_{25}`$（行 $`\omega^2`$、値 24）、$`e_{26}`$（父 $`\xi`$、値 12）、$`e_{27}`$（父 $`n`$、行 $`\gamma`$、値 6）と、$`\xi`$ から $`n`$ を経て $`\gamma`$ へ進む。(M2′) を $`t`$ の登りの値から出す形はまだ見つかっていない。

**行の優越は無い**（[scratch/rowdom.cjs](../scratch/rowdom.cjs)）. 補題 10.230 から $`\mathrm{row}\,e_{i_0} \ge \mathrm{row}\,d_{i_0}`$ である（$`e_{i_0}`$ の父は $`T(d_{i_0 - 1})`$ のより先にあり、行が低いので跳びが大きい）。しかし「すべての $`i`$ で $`\mathrm{row}\,e_i \ge \mathrm{row}\,d_i`$」は標準形でも成り立たない（d5 で 1294 組。例えば $`s' = (1,4,10,13)`$、$`v' = 8`$ では $`\mathrm{row}\,e_2 = 2 \lt \mathrm{row}\,d_2 = \omega`$）。

## 11. (CJ) と一般の山

**系 10.265**. (NC$`_{\mathrm{low}}^{H}`$) の組で $`\eta = d_m`$ が頂上なら、$`c \le f - 2`$ である。

証明. $`\pi(d_{i_0})`$ は $`s'`$ の列 $`f - 1`$ 以下にあり、補題 10.264 からその列は $`c`$ より大きい。∎

例えば $`s' = (1,5,29,177)`$（標準形、$`\eta = (3,13)`$、$`J = 2`$）では、列 $`c = 2 = f - 1`$ は頂上の行が $`\gamma = \omega^2 \cdot 2`$ だが、系 10.265 から組にならない。

(NC$`_{\mathrm{low}}^{H}`$) の組には $`\rho_0`$（$`T(\eta^-)`$ の上の、列が $`c`$ より小さく $`\mathrm{row}\,\rho_0^+ = \gamma`$ の節点）がある。c 型では (Esc) から $`\mathrm{row}\,\tau^+ \gt \gamma`$ なので $`\rho_0 \ne \tau`$ で、$`\rho_0`$ は $`\tau`$ より前にある。（$`s' = (1,5,34,309,1355,4628)`$ では、$`c = 2`$、$`\gamma \lt \beta'`$ の $`v'`$ が 64 個あり $`J = 2`$ だが、$`T(\eta^-) = (4,12), (1,3)`$ に $`\rho_0`$ が無いので組でない。）(CJ) の V の場合と J の場合を分けて考える。

**一般の山では成り立たない形**（[scratch/cjrand5.cjs](../scratch/cjrand5.cjs)、[scratch/cjrand7.cjs](../scratch/cjrand7.cjs)）. 次の (CJg) は偽である。

- (CJg) $`\nu^+`$ が頂上で $`v(\tau) \ge 2`$（$`\tau = P(\nu)`$）、(Esc) $`\mathrm{row}\,\tau^+ \gt \gamma`$、$`T(\nu)`$ の上で $`\tau`$ より前に $`\mathrm{row}\,\rho^+ = \gamma`$ の $`\rho`$ があり、$`\mathrm{col}\,\rho \lt a \lt \mathrm{col}\,\nu`$ で頂上の行が $`\gamma`$ 以上の列 $`a`$ があれば、$`J \le 1`$。

値の伸びの大きい乱数の列（値は 6000 以下）で、$`J \ge 2`$ の反例が 14 本の列に見つかり、そのうち $`(1,7,60,525,4352)`$、$`(1,7,58,512,3798,4202)`$、$`(1,6,43,328,1475)`$ は標準形である（kk-std、SEED $`= 12`$）。これらの反例では $`T(\nu)`$ は列 $`a`$ を最初の一歩で跳び越す（J の形）。この 14 本の列には、すべての $`v'`$ で調べても (ESS) の組（c 型、nodm 型）が無く、a 型の組だけがある。よって (CJ) の J の場合は、$`t`$ を使わずには示せない。（[scratch/genstd.cjs](../scratch/genstd.cjs) と初めの cjrand.cjs の乱数は、浮動小数の積が $`2^{53}`$ を超えて桁が落ち、すぐ周期に入っていた。そのため初めの数値は同じ数本の列の繰り返しだった。cjrand5.cjs 以降は mulberry32 を使う。）

**予想 (CJV)**（V の形）. 頂上でない節点 $`\nu = (X, \mu)`$ について、$`\nu^+`$ が頂上、$`v(\tau) \ge 2`$、(Esc)、$`J \ge 2`$ とする。このとき、$`T(\nu)`$ が $`\tau`$ より前に列 $`a \le X - 2`$（頂上の行が $`\gamma`$ 以上）の節点を通り、その後 $`\tau`$ より前に、列が $`a`$ より小さく $`\mathrm{row}\,\rho^+ = \gamma`$ の $`\rho`$ がある、ということは起こらない。

数値（[scratch/cjv.cjs](../scratch/cjv.cjs)、[scratch/cjvf.cjs](../scratch/cjvf.cjs)）. 乱数の列 20 万本で、$`\nu^+`$ が頂上、$`v(\tau) \ge 2`$、(Esc) の節点は $`J = 0`$ で 2054、$`J = 1`$ で 1082、$`J \ge 2`$ で 335 あり、(CJV) の形が起こるのは $`J = 0`$ で 46、$`J = 1`$ で 11、$`J \ge 2`$ で 0 だった。標本の山でも、$`J \ge 2`$ の節点（d6 で 85、rand-p4b で 75、rand-p4c で 50、rand-p4d で 18）で一度も起こらなかった（$`J \le 1`$ では d6 で 17、w2all で 109 起こる）。

**(CJ) の V の場合は (CJV) から出る.** c 型の V の場合の組で $`J \ge 2`$ とする。$`\nu = \eta^-`$（$`X = f`$）とすると、$`\nu^+ = \eta`$ は頂上、$`v(\tau) \ge 2`$、(Esc) は補題 10.252 による。$`T(\eta^-)`$ は $`\tau`$ より前に列 $`c`$ の $`p`$ を通り、$`c \le f - 2`$（系 10.265）、列 $`c`$ には行 $`\beta' \ge \gamma`$ の節点がある。$`\rho_0`$ は列が $`c`$ より小さいので $`T(\eta^-)`$ の上で $`p`$ より後にあり、(Esc) から $`\tau`$ より前にある。これは (CJV) に反する。∎

J の場合は (CJV) の形にならない（$`T(\eta^-)`$ は列 $`c`$ を通らない）。上の反例のとおり、一般の山の形では J の場合の $`J \ge 2`$ は起こるので、$`t`$ が要る。

**(CJV) のより強い形**（[scratch/cjv3.cjs](../scratch/cjv3.cjs)、[scratch/cjvf4.cjs](../scratch/cjvf4.cjs)、[scratch/expseed.cjs](../scratch/expseed.cjs)）. (CJV) の仮定のもとで、$`T(\nu)`$ が $`\tau`$ より前に列 $`a \le X - 2`$（頂上の行が $`\gamma`$ 以上）の節点 $`p`$ を通るとき、次の (CJV$`''`$) が数値で成り立った。(CJV$`''`$) なら $`p`$ と $`\tau`$ の間に節点が無いので、(CJV) が出る。

- (CJV$`''`$) $`J \ge 2`$ なら $`\mathrm{N}(p) = \tau`$ である。

乱数の列 20 万本では、$`J \ge 2`$ でそのような $`p`$ がある 81 個すべてで $`\mathrm{N}(p) = \tau`$ だった（$`\tau`$ は列 1〜3、行 $`\omega^2`$ か $`\omega^3`$）。$`J \le 1`$ では $`p`$ と $`\tau`$ の間に節点が一つある場合がある（$`J = 0`$ で 40、$`J = 1`$ で 19。その節点が $`\rho`$ になる）。$`\omega^2`$ の帯が出やすい列（$`s_1 \in [7, 12]`$、伸びは 6〜10 倍、値は 10000 以下、3 万本。[scratch/cjv5.cjs](../scratch/cjv5.cjs)）でも、$`J \ge 2`$ の 65 個すべてで $`\mathrm{N}(p) = \tau`$ で、$`J \le 1`$ では 227 個のうち 7 個で間に節点があった。合わせて $`J \ge 2`$ の 146 個で外れは 0 で、$`J \le 1`$ と同じ割合（約 4%）なら約 6 個出るはずである。標準形の種 $`(1,5)`$、$`(1,6)`$、$`(1,5,31)`$、$`(1,5,34)`$、$`(1,6,43)`$、$`(1,7,60)`$ から展開した 904 本（$`J \ge 2`$ の節点が 202）と、d6、w2all、rand-p4b、rand-p4c では、$`J \ge 2`$ で列 $`a \le X - 2`$ を通る場合そのものが無かった。

$`a \le X - 2`$ は外せない。$`s = (1,7,51,393,3166)`$、$`\nu = (4,20)`$（行 $`\omega^2 + \omega + 1`$、値 5）では、$`\tau = (1,3)`$（行 $`\omega^2`$、値 4）、$`J = 2`$、$`\gamma = \omega^2 \cdot 2`$ で、$`T(\nu) = (3,14), (2,8), (1,3)`$ である。$`p = (3,14)`$ は列 $`3 = X - 1`$（頂上の行 $`\omega^3`$）にあり、$`\mathrm{N}(p) = (2,8) \ne \tau`$、$`(2,9)`$ の行は $`\gamma`$ なので $`(2,8)`$ が $`\rho`$ になる。組では系 10.265 から $`c \le f - 2`$ なので、この形は (CJ) には関わらない。(CJV) の証明には、列 $`X - 1`$ の働き（補題 10.264 にあたるもの）を一般の山で捉える必要がある。

**J の場合は $`a \le X - 2`$ でも一般の形にならない**（[scratch/cjgp.cjs](../scratch/cjgp.cjs)、[scratch/cjgp2.cjs](../scratch/cjgp2.cjs)）. (CJg) の列 $`a`$ を $`a \le X - 2`$ に制限した形も偽で、乱数の列 13.5 万本で $`J \ge 2`$ の反例が 12 本の列に出た（例えば $`s = (1,6,43,360,1714,1533,1162)`$、$`\nu = (6,13)`$）。V の形は (CJV) から起こらないので、これらは J の形である。12 本のどれにも、すべての $`v'`$ で調べても (ESS) の組は無く、a 型の組だけがあった。よって (CJ) の J の場合（c 型の J の場合で $`J \le 1`$）は、$`t`$ を使って示す必要がある。

補題 10.264 から出る組の必要条件を足しても足りない（[scratch/cjgpn.cjs](../scratch/cjgpn.cjs)、[scratch/cjgp2n.cjs](../scratch/cjgp2n.cjs)）。

- (N64) ある $`1 \le i \le \mu`$ で $`\pi((X, i))`$ の列が $`a`$ より大きく、$`T((X, i - 1))`$ の上で $`\pi((X, i))`$ より後に列 $`a`$ 以上の節点がある。

(CJg) に $`a \le X - 2`$ と (N64) を足した形でも、乱数の列 15 万本で $`J \ge 2`$ の反例が 3 本の列に出た（$`(1,1,1,6,39,319,309,2716)`$、$`(1,1,1,8,67,582,565,4828)`$、$`(1,6,45,402,363,2502,1804,51)`$）。どれにも c 型の (NC$`_{\mathrm{low}}^{H}`$) の組は無い（例えば 1 本目の $`c = 4`$ の V の組は $`\rho_0`$ を持たない）。(N64) は $`t`$ の最後の列の最初の分かれ目だけを見る条件なので、$`t`$ の登り（補題 10.232）まで使う必要がある。

§12 以降は [35-jcase.md](35-jcase.md) に移した。35-jcase §3 で、§11 の (CJV) は標準形の列で偽と分かった（反例 (1,5,31,229,1916,3536)）。
