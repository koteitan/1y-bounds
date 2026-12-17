# (A) の枠の事実を marker の規則で (F) に帰着する

調べた日は 2026-12-16 である。[18-mkleaf.md](18-mkleaf.md) §3 の枠の事実のうち (T1$`_{\mathrm{mk}}`$)、(T2$`_{\mathrm{mk}}`$)、(Σ3$`_{\mathrm{mk}}`$)–(Σ5$`_{\mathrm{mk}}`$) を、[16-frame.md](16-frame.md) の補題 10.51、10.52、10.54 を marker の規則に移して、枠の対応 (F$`_{\mathrm{mk}}`$) と (FT2″$`_{\mathrm{mk}}`$) に帰着する。また、18-mkleaf §3.2 の後で残っていた (F$`_{\mathrm{mk}}`$) の $`r = c_r`$ の $`\rho`$ の部分を示す。これで (F$`_{\mathrm{mk}}`$) はすべて示したことになる。

## 0. 記号

18-mkleaf §3 に従う。$`a = W_k`$ を枠（$`c_r`$、$`x_0`$、$`w`$、$`\tau = \tau(a)`$）とし、$`u = \Psi^a(a)`$、$`t = a{\uparrow}x`$、$`t' = u{\uparrow}(x + w)`$ とする。(A) の場合、つまり $`t`$ の根の列 $`r`$ が $`r \ge c_r`$ で、$`t'`$ の根の列が $`r + w`$ の場合を考える。$`\varrho`$、$`\zeta`$、$`\varrho'`$、$`\zeta'`$ を $`\rho_t`$、$`q_t`$、$`\rho_{t'}`$、$`q_{t'}`$ の行とし、$`J = \mathrm{jump}(\varrho, \zeta)`$、$`J' = \mathrm{jump}(\varrho', \zeta')`$ とする。

$`M(a)`$ の列 $`c`$ について $`\mathcal{A}_c = \mathrm{Asc}^a_{\mathrm{mk}}(c)`$（$`(c, C)`$ が marker である $`a`$ の根の行 $`C`$ の集まり。$`\mathcal{A}_{c_r}`$ はすべての根の行）とし、$`\sigma_c = \sigma_{\mathcal{A}_c}`$、$`\psi_c = \bar\sigma_{\mathcal{A}_c}`$ とする（15-band §1）。$`\psi_c(\gamma)`$ は列 $`c`$ の行 $`\gamma`$ の実効の出現の行である。15-band の補題 10.41 (ii) から、$`\sigma_c(\gamma) \ne \psi_c(\gamma)`$ となるのは $`\gamma \in \mathcal{A}_c`$ のときだけで、そのとき $`\sigma_c(\gamma) = \gamma`$、$`\psi_c(\gamma) = \kappa^{(1)}_\gamma`$ である。$`\sigma_c \le \psi_c`$ で、どちらも狭義単調増加である。

$`\mathcal{R}_f`$、$`\mathcal{K}_f`$、$`\kappa^f_D`$、$`N_f(D)`$ は 16-frame の補題 10.48、10.49 と 15-band §1 のものである。補題 10.48–10.50 は枠 $`f`$ の山だけについての主張で、写しの規則によらない。

(F$`_{\mathrm{mk}}`$) は次の 3 つである（18-mkleaf の補題 10.76 の後）。

```math
\zeta' = \sigma_x(\zeta), \qquad \varrho' = \begin{cases} \sigma_r(\varrho) & (r \gt c_r) \cr \psi_r(\varrho) & (r = c_r) \end{cases}, \qquad J' = J.
```

$`\zeta'`$ の式と、$`r \gt c_r`$ の $`\varrho'`$ の式は 13-tie §8 から出る（18-mkleaf の補題 10.95 の後）。$`J' = J`$ は、行の 2 つの式から 18-mkleaf の補題 10.95 で出る。

## 1. (F$`_{\mathrm{mk}}`$) の $`r = c_r`$ の $`\rho`$ の部分

**補題 10.123.** (A) の場合で $`r = c_r`$ とする。$`\rho^*`$ を $`M(a)`$ の列 $`c_r`$ の行が $`\tau`$ より小さい最も高い節点とする。このとき $`\rho_t = \rho^*`$ か $`\varrho \ge \tau`$ であり、$`\varrho' = \psi_{c_r}(\varrho)`$ である。

証明. 06-k1 の補題 4.1 から、$`q_t`$ は $`M(a)`$ の列 $`x`$ の節点で初めて等号が出るもので、$`\rho_t`$ はその等号の節点（$`q_t`$ からの道の最初の等号の節点）である。$`t'`$ でも同じである。13-tie の (TIE)（行が $`\tau`$ より小さい節点）と補題 10.83（行が $`\tau`$ 以上の節点）から、$`(q_{t'}, \rho_{t'})`$ は $`(q_t, \rho_t)`$ の像である（13-tie §1 の「(A) の枠」と §8 の終わり）。等号の節点 $`z = \rho_t`$ の像は、次のとおりである（13-tie §3 の (R) の帰着の最後と、補題 10.83）。

- $`z`$ の行が $`\tau`$ 以上なら $`\varphi(z)`$、つまり写した山の列 $`\varphi_1(\mathrm{col}\,z)`$ の同じ行の節点（13-tie の (U)）。
- $`z = \rho^*`$ なら $`\psi(\rho^*)`$。
- $`z`$ が列 $`c_r`$ にあり、行が $`\tau`$ より小さく、$`z \ne \rho^*`$ なら、$`z`$ そのもの。

3 つ目の場合は $`\rho_{t'}`$ が列 $`c_r`$ にあり、根の列が $`r + w = x_0`$ であることに反する。よって $`\rho_t = \rho^*`$ か $`\varrho \ge \tau`$ である。

$`\varrho \ge \tau`$ なら、$`\rho_{t'} = \varphi(\rho_t)`$ は列 $`x_0`$ の行 $`\varrho`$ の節点である。根の行の帯はどれも $`\tau`$ より下にあるので、$`\psi_{c_r}(\varrho) = \varrho = \varrho'`$ である。

$`\rho_t = \rho^*`$ なら、13-tie の補題 10.82 (i) から、$`\rho_{t'} = \psi(\rho^*)`$ は、写した山の列 $`x_0`$ の行が $`\tau`$ より小さい最も高い節点、つまり $`M(a)`$ の列 $`x_0`$ の頂上のすぐ下の節点 $`q_a`$ である。$`\pi(u^*) = P(q_a) = \rho^*`$ なので（11-ss の補題 10.19 の証明）、06-k1 の補題 4.1 を枠 $`a`$ に使うと $`\tau = \mathrm{row}(q_a) + \omega^{J_a}`$、$`J_a = \mathrm{jump}(\mathrm{row}(\rho^*), \mathrm{row}(q_a))`$ である。

- $`J_a = 0`$ なら $`\mathrm{row}(q_a) = \mathrm{row}(\rho^*)`$ で、16-frame の補題 10.48、10.49（$`f = a`$）から $`\rho^*`$ は根の行でない。$`\rho^*`$ は列 $`c_r`$ の行なので、$`C \lt \mathrm{row}(\rho^*) \in S_C`$ となる根の行 $`C`$ も無い（$`C`$ は $`S_C`$ の中の列 $`c_r`$ の最も高い行）。よって $`\psi_{c_r}(\varrho) = \varrho = \mathrm{row}(q_a) = \varrho'`$ である。
- $`J_a \ge 1`$ なら、16-frame の補題 10.48、10.49 から $`\rho^*`$ は根の行で、$`S_{\rho^*} = B_{J_a}(\rho^*)`$ である。$`\mathrm{hd}(\mathrm{row}(\rho^*), \mathrm{row}(q_a)) \lt J_a`$ なので $`\mathrm{row}(q_a) \in S_{\rho^*}`$ で、$`q_a`$ は列 $`x_0`$ の行が $`\tau`$ より小さい最も高い節点なので、$`\kappa^{(1)}_{\mathrm{row}(\rho^*)} = \mathrm{row}(q_a)`$ である。よって $`\psi_{c_r}(\varrho) = \kappa^{(1)}_\varrho = \varrho'`$ である。∎

18-mkleaf の補題 10.95 の後に書いた「境界の列 $`x_0`$ の行 $`C`$ の節点と行 $`\kappa^{(1)}_C`$ の節点のどちらが $`\rho_{t'}`$ になるか」は、13-tie §3 の (Ch) の $`c = \rho^*`$ の場合（$`P_R(\psi(\rho^*)) = P(\rho^*)`$）で決まっていた。(TIE) の記録の列は、列 $`x_0`$ に入るとき、行 $`C`$ の節点ではなく実効の出現 $`\psi(\rho^*)`$ を通る。

[tools/kk-rhoasc.cjs](../tools/kk-rhoasc.cjs)（$`k = 0, 1`$）で、(A) かつ $`r = c_r`$ の組がどれも $`\rho_t = \rho^*`$ か $`\varrho \ge \tau`$ であることを確かめた。$`k = 0`$ では、d5 で 2289 組と 357 組、d6-1 で 4413 組と 517 組、幅優先 3000 個で 1087 組と 892 組だった。

## 2. $`\rho_t`$ と $`q_t`$ が根の行のとき

**補題 10.124.** (A) の場合で次が成り立つ。

- (i) $`\zeta \in \mathcal{A}_x`$ なら $`\varrho = \zeta`$ である。
- (ii) $`r \gt c_r`$ で $`\varrho \in \mathcal{A}_r`$ なら $`\varrho = \zeta`$ である。
- (iii) $`J \ge 1`$ なら $`\varrho' = \psi_r(\varrho)`$、$`\zeta' = \psi_x(\zeta)`$ である。つまり (F$`_{\mathrm{mk}}`$) は公式の規則の (F)（16-frame）と同じ形になる。

証明. (i)：$`r \gt c_r`$ なら、18-mkleaf の補題 10.77 (c) から $`\zeta \in \mathcal{A}_r`$ で、$`(r, \zeta)`$ がある。$`r = c_r`$ なら、根の行 $`\zeta`$ は列 $`c_r`$ の行である。どちらでも、`root_index_le`（16-frame の補題 10.49、$`f = t`$）から $`\zeta \le \varrho`$ である。$`\varrho \le \zeta`$ なので $`\varrho = \zeta`$ である。

(ii)：$`D = \varrho`$ とし、$`\varrho \lt \zeta`$ と仮定する。$`D`$ は $`\sigma_r`$ で動かないので（$`D`$ 自身は動かさず、$`C \lt D \in S_C`$ となる根の行 $`C`$ は無い）、(F$`_{\mathrm{mk}}`$) から $`\varrho' = D`$ で、$`J' = J \ge 1`$ である。06-k1 の補題 4.1 から $`\tau(t')`$ は $`\omega^{J'}`$ の倍数で $`\zeta'`$ より大きいので、極限順序数で、$`D + 1 \lt \tau(t')`$ である。

一方、11-ss の補題 10.20 (b)（枠 $`a`$、区画 1、列 $`r \in (c_r, x_0]`$）から、$`M(u)`$ の列 $`r + w`$ には、$`D \lt \gamma \le \kappa^{(1)}_D`$、$`\mathrm{ex}_1(\gamma) \le g(r, D)`$ となる行 $`\gamma`$ の節点がある。11-ss の補題 10.19 (i)、(ii) から $`D \in \mathcal{B}_1`$、$`D \lt \kappa^{(1)}_D`$ なので、$`D + 1 \le \kappa^{(1)}_D`$ で $`\mathrm{ex}_1(D + 1) \le 1`$ である。$`r \gt c_r`$ なので $`g(r, D) \ge 1`$ である。よって $`(r + w, D + 1)`$ がある。$`M(t')`$ の列 $`r + w`$ は $`M(u)`$ の列 $`r + w`$ と同じなので、$`D + 1 \in \mathcal{R}_{t'}`$ である。16-frame の補題 10.49（$`f = t'`$）から、$`\mathcal{R}_{t'}`$ の行で $`\tau(t')`$ より小さいものは $`\varrho' = D`$ 以下なので、$`D + 1 \lt \tau(t')`$ に反する。

(iii)：$`J \ge 1`$ なら $`\varrho \lt \zeta`$ なので、(i) から $`\zeta \notin \mathcal{A}_x`$ で $`\sigma_x(\zeta) = \psi_x(\zeta)`$ である。$`r \gt c_r`$ なら (ii) から $`\varrho \notin \mathcal{A}_r`$ で $`\sigma_r(\varrho) = \psi_r(\varrho)`$ である。$`r = c_r`$ ではもともと $`\psi_r`$ である。∎

$`J = 0`$ なら、16-frame の補題 10.48、10.49 から $`\rho_t`$ は $`t`$ の根の行でなく、$`J' = 0`$ から $`\rho_{t'}`$ も $`t'`$ の根の行でない。

[tools/kk-rhoasc.cjs](../tools/kk-rhoasc.cjs) では、(ii) の前提を満たす組（$`r \gt c_r`$ で $`\varrho \in \mathcal{A}_r`$）は d5 と d6-1 で 124 組、幅優先 3000 個で 38 組（$`k = 0`$）で、どれも $`\varrho = \zeta`$ だった。(i) の前提を満たす組も同じ数で、どれも $`\varrho = \zeta`$ だった。

## 3. (T1$`_{\mathrm{mk}}`$) と (Σ3$`_{\mathrm{mk}}`$)

**補題 10.125**（16-frame の補題 10.51 の marker の規則の形）. (A) の場合とする。$`\mathcal{R}_t`$ の行 $`D \le \varrho`$ について、$`D`$ が $`t`$ の根の行であることと、$`\psi_r(D)`$ が $`t'`$ の根の行であることは同じで、そのとき $`L_{\psi_r(D)} = L_D`$ である。$`t'`$ の根の行で $`\psi_r(D)`$（$`D \in \mathcal{R}_t`$）の形でないものは、どれも、ある $`C \in \mathcal{A}_r`$ の $`(C, \kappa^{(1)}_C)`$ の行である。

$`t`$ の根の行はどれも $`\varrho`$ 以下なので（補題 10.49）、前半は (T1$`_{\mathrm{mk}}`$) と (Σ3$`_{\mathrm{mk}}`$) である。

証明. 16-frame の補題 10.51 の証明を、次のとおり読み替える。$`\mathcal{A} = \mathcal{A}_r`$、$`\sigma = \sigma_r`$、$`\psi = \psi_r`$ とする。

1. (a)、(b)、(c) の根拠. (a) $`\mathcal{A} \subseteq \mathcal{R}_t`$ は、marker の定義（$`(r, C)`$ が marker の節点）から出る。(b)、(c) は、$`r \gt c_r`$ なら、12-leaves の補題 10.28 の代わりに 11-ss の補題 10.20（枠 $`a`$、区画 1）から出る。(a) の像の行は $`\sigma(\gamma)`$ で、写し (b) は $`(C, \kappa^{(1)}_C]`$（$`C \in \mathcal{A}`$）の行であり、$`\kappa^{(1)}_C \in \mathcal{B}_1`$ のはみ出しは 0 である。行 $`\tau`$ 以上は 13-tie の (U) から同じ行である。$`r = c_r`$ なら、12-leaves §5 の最初の項目（marker の規則の組み立ての列 $`x_0`$）から $`\mathcal{R}_{t'}`$ は $`\mathcal{B}_1`$ と列 $`c_r`$ の行で $`\tau`$ 以上のものの和で、(b) は 11-ss の補題 10.19 (i)、(c) は 16-frame の補題 10.50（$`f = a`$）から出る。どちらも規則によらない。
2. $`D \lt \varrho`$ の次の行. $`\psi(D)`$ の $`\mathcal{R}_{t'}`$ での次の行が $`E`$ であることと、$`\mathrm{hd}(\psi(D), E) = \mathrm{hd}(D, D^+)`$ の証明は、(a)–(c) と $`\sigma`$、$`\psi`$ の性質しか使わないので、そのまま使える。
3. $`\varrho'`$ との比較. 元の証明は (F) の $`\psi(\rho_t) = \rho_{t'}`$ を使う。$`J \ge 1`$ なら、補題 10.124 (iii) からこれが成り立つ。$`J = 0`$ で $`\varrho' = \psi(\varrho)`$ なら、元の証明と同じである。$`J = 0`$ で $`\varrho' \ne \psi(\varrho)`$ なら、$`r \gt c_r`$、$`\varrho \in \mathcal{A}`$、$`\varrho' = \varrho`$ である。このとき $`D \lt \varrho`$ について $`\psi(D) \lt \varrho'`$ である。実際、$`C \le D \in S_C`$ となる $`C \in \mathcal{A}`$ があれば $`\psi(D) \in S_C`$ で、$`\varrho \gt C`$ は列 $`c_r`$ の行なので $`S_C`$ に入らず、$`\varrho \ge \beta^+_C \gt \psi(D)`$ である。無ければ $`\psi(D) = D \lt \varrho`$ である。どちらの場合も、16-frame の補題 10.49（$`f = t'`$）から $`N_{t'}(\psi(D)) = \mathrm{hd}(\psi(D), E) = N_t(D)`$ である。
4. $`D = \varrho`$. 補題 10.95 から $`N_{t'}(\varrho') = J' = J = N_t(\varrho)`$ である。$`J \ge 1`$ なら $`\varrho' = \psi(\varrho)`$ で、水準も等しい。$`J = 0`$ なら $`\varrho`$ は $`t`$ の根の行でない。$`\psi(\varrho) = \varrho'`$ なら $`N_{t'}(\psi(\varrho)) = 0`$ で、$`t'`$ の根の行でもない。$`\psi(\varrho) \ne \varrho'`$ なら、$`\psi(\varrho) = \kappa^{(1)}_\varrho \gt \varrho'`$ は (b) から $`\mathcal{R}_{t'}`$ の行で、補題 10.49（$`f = t'`$）から $`\tau(t')`$ 以上なので、根の行でない。
5. 後半. $`E'`$ を、$`\psi(D)`$ の形でない $`t'`$ の根の行とする。$`J \ge 1`$ なら $`\varrho' = \psi(\varrho)`$ は $`\psi(D)`$ の形で、$`J = 0`$ なら $`\varrho'`$ は根の行でないので、$`E' \ne \varrho'`$ で、補題 10.49 から $`E' \lt \varrho'`$ である。その後は元の証明と同じで、$`E' = C \in \mathcal{A}`$ の場合の $`C + 1 \in \mathcal{R}_{t'}`$ は、$`r \gt c_r`$ なら補題 10.124 (ii) の証明と同じく 11-ss の補題 10.20 (b) から（marker の世代の数 $`g(r, C)`$ は 1 以上）、$`r = c_r`$ なら 16-frame の補題 10.50（$`f = a`$）から出る。∎

## 4. (T2$`_{\mathrm{mk}}`$) と (Σ5$`_{\mathrm{mk}}`$)

**補題 10.126**（16-frame の補題 10.52 の marker の規則の形）. (A) の場合で、$`t`$ の根の行 $`D`$ について、次が成り立つ。

- $`a`$ の根の行 $`C \le D \in S_C`$ があれば、$`C \in \mathcal{A}_r`$ と $`C \in \mathcal{A}_x`$ は同じである。よって $`\psi_r(D) = \psi_x(D)`$ で、これを $`\psi(D)`$ と書く。
- $`\chi(\gamma) = \psi(D) + (-D + \gamma)`$ とすると、$`\chi`$ は $`\mathcal{K}_t \cap S_D \cap [D, \infty)`$ を $`\mathcal{K}_{t'} \cap S_{\psi(D)} \cap [\psi(D), \infty)`$ の上に移し、前者の上で $`\chi = \psi_x`$ である。

とくに $`\kappa^{t'}_{\psi(D)} = \psi_x(\kappa^t_D)`$（(T2$`_{\mathrm{mk}}`$)）で、(Σ5$`_{\mathrm{mk}}`$) が成り立つ。

証明. 1 つ目. $`r \gt c_r`$ とする。$`(r, C)`$ があれば、18-mkleaf の補題 10.77 (a) から出る。無ければ $`C \notin \mathcal{A}_r`$ で、$`C \in \mathcal{A}_x`$ なら $`C \le D \le \zeta`$ と補題 10.77 (c) から $`C \in \mathcal{A}_r`$ となり矛盾するので、$`C \notin \mathcal{A}_x`$ である。

$`r = c_r`$ なら $`C \in \mathcal{A}_r`$ なので、$`C \in \mathcal{A}_x`$ を示す。$`C \le D \le \varrho \le \zeta`$ で、$`C = \zeta`$ なら $`D = \varrho = \zeta`$、$`J = 0`$ となり、$`D`$ が根の行であることに反する（補題 10.124 の後の注意）。よって $`C \lt \zeta`$ である。$`M(t)`$ で $`P(q_t) = \rho_t`$ で、$`(c_r, C)`$ があり $`C \le \varrho`$ なので、`P_rowShadow` から $`(x, C)`$ があり、$`M(t)`$ で $`(x, C)`$ からの行 $`C`$ の $`P`$ の鎖は $`(c_r, C)`$ に着く。$`C \lt \zeta`$ なので、$`(x, C)`$ のすぐ上の節点は $`q_t`$ 以下にあり、それとその父は $`M(a)`$ と $`M(t)`$ で同じである（06-k1 の補題 4.1）。列 $`x`$ より左も同じなので、$`M(a)`$ でも鎖は $`(c_r, C)`$ に着き、$`C \in \mathcal{A}_x`$ である（18-mkleaf の補題 10.95 の証明の 2 と同じ議論）。

2 つ目. 16-frame の補題 10.52 の証明を、次のとおり読み替える。$`\mathcal{X}`$、$`\mathcal{X}'`$ を $`M(a)`$ の列 $`x`$、$`M(u)`$ の列 $`x + w`$ の行の集まりとする。06-k1 の補題 4.1 と (T3$`_{\mathrm{mk}}`$) から $`\mathcal{K}_t = \mathcal{X} \cap [0, \zeta]`$、$`\mathcal{K}_{t'} = \mathcal{X}' \cap [0, \zeta']`$ で、(F$`_{\mathrm{mk}}`$) から $`\zeta' = \sigma_x(\zeta)`$ である。

- (a′) $`C' \in \mathcal{A}_x`$、$`C' \le \zeta`$ なら $`C' \in \mathcal{R}_t`$ である。$`r \gt c_r`$ なら補題 10.77 (c) から $`C' \in \mathcal{A}_r`$ で $`(r, C')`$ がある。$`r = c_r`$ なら $`C'`$ は列 $`c_r`$ の行である。
- (b′) $`\psi_x(\mathcal{X}) \subseteq \mathcal{X}'`$ である。11-ss の補題 10.20 から、$`\gamma \notin \mathcal{A}_x`$ の像の行は $`\sigma_x(\gamma) = \psi_x(\gamma)`$ で、$`\gamma \in \mathcal{A}_x`$ なら $`\psi_x(\gamma) = \kappa^{(1)}_\gamma`$ は写し (b) の一番上の行（はみ出し 0）である。
- (c′) $`\mathcal{X}'`$ の行は、$`\psi_x(\gamma)`$（$`\gamma \in \mathcal{X}`$）か、ある $`C' \in \mathcal{A}_x`$ の $`[C', \kappa^{(1)}_{C'})`$ の行である。補題 10.20 から、$`\mathcal{X}'`$ の行は $`\sigma_x(\gamma)`$ か $`(C', \kappa^{(1)}_{C'}]`$ の行で、$`\sigma_x(\gamma) \ne \psi_x(\gamma)`$ となるのは $`\gamma = C' \in \mathcal{A}_x`$、$`\sigma_x(\gamma) = C'`$ のときだけで、$`\kappa^{(1)}_{C'} = \psi_x(C')`$ である。
- (d′) $`C' \in \mathcal{A}_x`$ は $`(\zeta, \zeta']`$ に入らない。元の証明の $`\psi_x(q)`$ を $`\sigma_x(\zeta)`$ に替えると同じである（$`\sigma_x(\zeta) \ne \zeta`$ なら、$`C''' \lt \zeta \in S_{C'''}`$ となる $`C''' \in \mathcal{A}_x`$ があり、$`\sigma_x(\zeta) \in S_{C'''}`$ である）。

元の証明の 1 と 3 は、(a′)–(d′)、1 つ目の主張、$`\zeta' \le \psi_x(\zeta)`$ と $`\psi_x`$ の狭義単調性しか使わない（3 で $`\psi_x(\gamma) = \gamma' \le \zeta' \le \psi_x(\zeta)`$ から $`\gamma \le \zeta`$ を出す）。元の証明の 2 は、$`\gamma \in \mathcal{K}_t \cap S_D \cap [D, \infty)`$ について $`\psi_x(\gamma) \le \zeta'`$ を使う。$`\zeta \notin \mathcal{A}_x`$ なら $`\zeta' = \psi_x(\zeta)`$ で、単調性から出る。$`\zeta \in \mathcal{A}_x`$ なら、補題 10.124 (i) から $`\varrho = \zeta`$、$`J = 0`$ で、$`D`$ は根の行なので $`D \lt \varrho`$、$`D^+ \le \zeta`$ である。$`S_D`$ は $`D`$ を含み $`D^+`$ を含まない区間なので $`\gamma \lt D^+ \le \zeta`$ である。$`C'' \le \gamma \in S_{C''}`$ となる $`C'' \in \mathcal{A}_x`$ があれば、$`\psi_x(\gamma) \in S_{C''}`$ で、$`\zeta \gt C''`$ は列 $`c_r`$ の行なので $`S_{C''}`$ に入らず、$`\psi_x(\gamma) \lt \zeta = \sigma_x(\zeta) = \zeta'`$ である。無ければ $`\psi_x(\gamma) = \gamma \lt \zeta'`$ である。最後の $`\kappa^{t'}_{\psi(D)} = \chi(\kappa^t_D) = \psi_x(\kappa^t_D)`$ も元と同じである。∎

## 5. (Σ4$`_{\mathrm{mk}}`$)

**補題 10.127**（16-frame の補題 10.54 の marker の規則の形）. (A) の場合で (FT2$`_{\mathrm{mk}}`$) を仮定すると、(Σ4$`_{\mathrm{mk}}`$) は次の (FT2″$`_{\mathrm{mk}}`$) と同じである。

> (FT2″$`_{\mathrm{mk}}`$) $`M(\Psi^a(b))`$ の列 $`X + w`$ で $`t'`$ の枠で上がる行のうち、$`\psi(D)`$（$`D \in \mathrm{Asc}^t_{\mathrm{mk}}(X)`$）の形でないものは、どれもある $`C \in \mathrm{Asc}^a_{\mathrm{mk}}(X)`$ の開区間 $`(C, \kappa^{(1)}_C)`$ に入る。

(FT2$`_{\mathrm{mk}}`$) の後半は、この行が写し (b) の行、つまり $`(C, \kappa^{(1)}_C]`$ に入ることなので、(FT2″$`_{\mathrm{mk}}`$) は (FT2$`_{\mathrm{mk}}`$) の後半から $`\kappa^{(1)}_C`$ を除いたものである。

証明. 16-frame の補題 10.54 の証明は、補題 10.41、補題 10.49、補題 10.51 の後半と、その証明の (b) しか使わない。補題 10.51 を補題 10.125 に替える。$`E \ne \rho_{t'}`$ を使う所は、$`J \ge 1`$ なら $`\varrho' = \psi_r(\varrho)`$（補題 10.124 (iii)）で $`E`$ はこの形でないから、$`J = 0`$ なら $`\rho_{t'}`$ は上がる根の行でないから、成り立つ。∎

(Σ4$`_{\mathrm{mk}}`$) の数値（18-mkleaf §3.2 の表。d5 で 5358 個、d6-1 で 68338 個の行、外れ 0）は、補題 10.127 から (FT2″$`_{\mathrm{mk}}`$) の数値でもある。

## 6. (FT1$`_{\mathrm{mk}}`$)

ここでは $`j \ge 1`$、$`b = t[j-1]_{\mathrm{mk}}`$、$`\lambda = x - r`$ とする。18-mkleaf の補題 10.69 から $`M(b) = R_{\mathrm{mk}}(t, j - 1)`$、$`M(t[j]_{\mathrm{mk}}) = R_{\mathrm{mk}}(t, j)`$ である。$`\varphi^t_i`$ は、列 $`c \ge r`$ を $`c + i\lambda`$ に移し、$`r`$ より左の列を動かさない。組み立て（[tools/kk-hybrid.cjs](../tools/kk-hybrid.cjs) の `expandMountain`）では、区画 $`i \ge 1`$ の列 $`c + i\lambda`$（$`c \in (r, x]`$）は $`M(t)`$ の列 $`c`$ を写したもので、区画 0 の列 $`x`$ は組み立て直した境界の列である。13-tie の (U) を枠 $`t`$ と区画 $`i`$ で使う。

- (U$`_i`$) 区画 $`i`$ の列 $`c + i\lambda`$ の行 $`\tau(t)`$ 以上の節点は、$`c \lt x`$ なら $`M(t)`$ の列 $`c`$ の、$`c = x`$ なら列 $`r`$ の、行 $`\tau(t)`$ 以上の節点と同じ行にあり、父の列は元の父の列の $`\varphi^t_i`$ である（区画 0 の列 $`x`$ でも、$`\varphi^t_0`$ を恒等として同じ）。

組み立ての最後の段（行 $`\tau(t)`$ 以上の節点をそのまま出す段）がこの形で、父の節点は父の列の、行が自分より小さい最も高い節点である。

**補題 10.128**（(FT1$`_{\mathrm{mk}}`$) の帰着）. (A) の場合で、$`r = c_r`$ なら (FT1$`_{\mathrm{mk}}`$) が成り立つ。$`r \gt c_r`$ なら、(RC$`_{\mathrm{mk}}`$)（$`b`$ と $`t[j]_{\mathrm{mk}}`$ の両方で）から (FT1$`_{\mathrm{mk}}`$) が出る。

証明. $`X \gt \max(r, c_r)`$ を $`b`$ の列、$`C`$ を $`a`$ の根の行とし、$`(r, C)`$ があるとする。

1. $`C`$ の位置. 補題 10.49（$`f = t`$）から、列 $`r`$ の行で $`\tau(t)`$ より小さいものは $`\varrho \le \zeta`$ 以下なので、$`C \lt \zeta`$、$`C = \varrho = \zeta`$、$`C \ge \tau(t)`$ のどれかである。$`r = c_r`$ なら、$`C \lt \zeta`$ である。実際、補題 10.123 から $`\rho_t = \rho^*`$ か $`\varrho \ge \tau`$ で、どちらでも $`a`$ の根の行は $`\varrho`$ 以下である。$`C = \varrho = \zeta`$ とすると、(F$`_{\mathrm{mk}}`$) から $`\varrho' = \psi_{c_r}(C) = \kappa^{(1)}_C \gt C = \sigma_x(C) = \zeta'`$（11-ss の補題 10.19 (ii)）となり、$`\varrho' \le \zeta'`$ に反する。
2. 区画の中の行の中の父. $`i \ge 1`$ とし、区画 $`i`$ の列 $`c + i\lambda`$（$`c \in (r, x]`$）の行 $`C`$ の節点を考える。$`M(t)`$ で $`P(c, C)`$ が行 $`C`$ の節点 $`(c'', C)`$ なら、写した山での $`P(c + i\lambda, C)`$ は $`(\varphi^t_i(c''), C)`$ で、そうでなければ行 $`C`$ に $`P`$ は無い。
   - $`C \lt \zeta`$ なら、$`C`$ は列 $`r`$ の行で $`\mathrm{row}(q_t)`$ より小さいので、18-mkleaf の補題 10.70 の証明の 3 を枠 $`t`$ で使えば出る。
   - $`C \ge \tau(t)`$、$`c \lt x`$ なら、(U$`_i`$) から $`(c + i\lambda, C)`$ とそのすぐ上の節点は $`(c, C)`$ とそのすぐ上の節点の写しで、父の列は $`\varphi^t_i(c'')`$ である。列 $`\varphi^t_i(c'')`$ の行 $`\tau(t)`$ 以上の行は、列 $`c''`$ のもの（$`c'' = r`$ なら、境界の列なので列 $`r`$ のもの）と同じで、$`\tau(t)`$ より小さい行はどれも $`C`$ より小さい。よって父は $`(\varphi^t_i(c''), C)`$ で、$`(c'', C)`$ が無ければ行 $`C`$ に無い。
   - $`C = \zeta`$、$`c \lt x`$ なら、$`J = 0`$、$`\tau(t) = \zeta + 1`$ である。写した列の行で $`\tau(t)`$ より小さいものは、11-ss の補題 10.20 の像と写し (b) で、どれも $`\zeta`$ 以下である（写し (b) は $`t`$ の根の行 $`D \le \varrho`$ の帯の中にある）。$`\zeta`$ は根の列の行なので $`\sigma^t`$ で動かず、$`(c + i\lambda, \zeta)`$ は $`(c, \zeta)`$ の像で、すぐ上の節点は行 $`\tau(t)`$ 以上なので、2 つ目の場合と同じになる。境界の列の $`\tau(t)`$ より小さい行は根の列の行をすべて含む（11-ss の補題 10.20 の「さらに」）。
3. 列 $`x`$ の写し. 区画 0 の列 $`x`$（組み立て直した境界の列）で、$`C \lt \zeta`$ なら、$`(x, C)`$ とそのすぐ上の節点と父は $`M(t)`$ と同じである（行が $`\tau(t)`$ より小さい部分は $`M(t)`$ の列 $`x`$ と同じ）。$`C = \zeta`$ か $`C \ge \tau(t)`$ なら、(U$`_0`$) から $`(x, C)`$ のすぐ上の節点は $`(r, C)`$ のすぐ上の節点と同じ行にあり、父の列は同じ $`\mathrm{col}\,P(r, C) \lt r`$ なので、$`P(x, C) = P(r, C)`$ である。区画 $`i \ge 1`$ の列 $`x + i\lambda`$ では、$`C \lt \zeta`$ なら 2 から $`P(x + i\lambda, C)`$ は $`(\varphi^t_i(\mathrm{col}\,P(x, C)), C)`$ で、$`C = \zeta`$ か $`C \ge \tau(t)`$ なら、行 $`\tau(t)`$ 以上の部分は列 $`r`$ の写し（(U$`_i`$)）なので、同じく $`P(x + i\lambda, C) = P(r, C)`$ である。
4. 2 つの鎖. $`X = c + i\lambda`$（$`c \in (r, x]`$、$`i \ge 0`$。$`i = 0`$、$`c \lt x`$ の列は $`M(t)`$ の列そのもので、$`i = 0`$、$`c = x`$ は区画 0 の列 $`x`$）と書くと、$`M(t[j])`$ の列 $`X + \lambda`$ は区画 $`i + 1`$ の列である。2、3 から、$`M(b)`$ の $`(X, C)`$ からの行 $`C`$ の $`P`$ の鎖と、$`M(t[j])`$ の $`(X + \lambda, C)`$ からの鎖は、$`M(b)`$ の鎖が列 $`r`$ に着くか列 $`r`$ より左に移るまで、列を $`\lambda`$ ずらして（列 $`r`$ 以上の列 $`c'`$ を $`c' + \lambda`$ に）並んで進む。区画の境界の列 $`r + i\lambda`$ は区画 $`i - 1`$ の列 $`x`$ の写し（$`i = 1`$ なら区画 0 の列 $`x`$）で、そこからは 2、3 の $`c = x`$ の場合が続く。$`M(b)`$ の鎖が列 $`r`$ より左に移れば、$`M(t[j])`$ の鎖も同じ節点に移り、その後は同じである。$`M(b)`$ の鎖が $`(r, C)`$ に着けば、$`M(t[j])`$ の鎖は $`(x, C)`$ に着き、そこからは $`M(t[j])`$ の列 $`x`$ からの鎖である。これが (FT1$`_{\mathrm{mk}}`$) (ii) の形である。
5. 上がるかどうか. 4 の後者の場合、$`M(t[j])`$ の $`(x, C)`$ からの鎖は、$`C \lt \zeta`$ なら $`M(t)`$ の鎖と同じで、`P_rowShadow`（$`M(t)`$ で $`P(q_t) = \rho_t`$、$`C \le \varrho`$）から $`(r, C)`$ に着く。$`C = \zeta`$ か $`C \ge \tau(t)`$ なら、3 から $`P(r, C)`$ に移る。$`r \gt c_r`$ なので、どちらでも、その後は $`M(a)`$ の $`(r, C)`$ からの鎖と同じ節点をたどる。$`r = c_r`$ なら 1 から $`C \lt \zeta`$ で、鎖は $`(c_r, C)`$ に着く。よって、どの場合も、2 つの鎖は $`(c_r, C)`$ に着くかどうかが同じである。

(i)：$`r = c_r`$ なら $`(r, C)`$ はいつもあるので、5 から (i) が出る。$`r \gt c_r`$ とする。$`C`$ が $`M(b)`$ の列 $`X`$ か $`M(t[j])`$ の列 $`X + \lambda`$ で枠 $`a`$ の上がる行なら、(RC$`_{\mathrm{mk}}`$)（$`t[j] = t[(j + 1) - 1]`$ にも使う）から $`(r, C)`$ があり、5 から両方で上がる。どちらでも上がらなければ、それで一致している。(ii) は 4 である。∎

[tools/kk-ft1mk.cjs](../tools/kk-ft1mk.cjs) の (ii′) の数え方（d5、$`k = 0`$）では、$`r \gt c_r`$ の組は、鎖が列 $`r`$ を通り $`C \lt \tau(t)`$ が 1965、$`C \ge \tau(t)`$ が 10、通らず $`C \lt \tau(t)`$ が 246、$`C \ge \tau(t)`$ が 34 で、$`r = c_r`$ の 3865 組はどれも $`C \lt \tau(t)`$ だった（1 の後半のとおり）。$`C \ge \tau(t)`$ では、$`M(t[j])`$ の $`x`$ からの段の数は $`M(b)`$ の $`r`$ からの段の数に等しかった（3 のとおり）。

## 7. (FT2$`_{\mathrm{mk}}`$) の前半

(FT2$`_{\mathrm{mk}}`$) を次の 2 つに分ける。

- (FT2a$`_{\mathrm{mk}}`$) $`D \in \mathrm{Asc}^t_{\mathrm{mk}}(X)`$（$`M(b)`$ で）なら、$`\psi(D) = \psi_X(D)`$ は $`M(\Psi^a(b))`$ の列 $`X + w`$ で枠 $`t'`$ の上がる行で、$`g^{t'}(X + w, \psi(D)) = g^t(X, D)`$ である。
- (FT2b$`_{\mathrm{mk}}`$) 枠 $`t'`$ で上がるほかの行は、どれも $`\Psi^a`$ の写し (b) の行である。

補題 10.127 の (FT2″$`_{\mathrm{mk}}`$) は (FT2b$`_{\mathrm{mk}}`$) を強めたものである（開区間 $`(C, \kappa^{(1)}_C)`$ の行は写し (b) の行）。

**補題 10.129**（(FT2a$`_{\mathrm{mk}}`$) の帰着）. (A) の場合で、$`r = c_r`$ なら (FT2a$`_{\mathrm{mk}}`$) が成り立つ。$`r \gt c_r`$ なら、(Σ1$`_{\mathrm{mk}}`$)（18-mkleaf の補題 10.78 から (RC$`_{\mathrm{mk}}`$) で出る）から (FT2a$`_{\mathrm{mk}}`$) が出る。

証明. $`M(b)`$ の $`(X, D)`$ からの行 $`D`$ の $`P`$ の鎖の列を $`d_0 = X \gt d_1 \gt \cdots \gt d_g = r`$ とする。$`C \le D \in S_C`$ となる $`a`$ の根の行 $`C`$ を（あれば）とる。$`\Psi^a(b)`$ の列 $`c + w`$（$`c \gt c_r`$）は、11-ss の補題 10.20 の形（枠 $`a`$、区画 1。上がる行と世代の数は $`M(b)`$ の行の中の $`P`$ の鎖で決める）で、列 $`x_0`$ は $`\mathcal{B}_1`$ と列 $`c_r`$ の行 $`\tau`$ 以上の行を持つ。

1. 一定性. $`C`$ について、$`i \lt g`$ のすべての $`d_i`$ で $`C \in \mathcal{A}_{d_i}`$ か、すべてで $`C \notin \mathcal{A}_{d_i}`$ である。$`r \gt c_r`$ なら $`i = g`$ も含む。

   $`P`$ の鎖は探し方の道 $`T((X, D))`$ の記録を順にたどる（18-mkleaf の補題 10.93 の証明の 1）。19-bcase の補題 10.87 (ii)（探し方の道に沿った行の包含）から、$`i \lt i'`$ なら列 $`d_{i'}`$ の $`D`$ 以下の行は列 $`d_i`$ の行でもある。`P_rowShadow` から、列 $`d_{i'}`$ に行 $`C`$ の節点があれば、$`(d_i, C)`$ からの行 $`C`$ の鎖は $`(d_{i'}, C)`$ に着く。

   $`r = c_r`$ なら、$`(c_r, C)`$ があるので、どの $`i`$ でも $`(d_i, C)`$ からの行 $`C`$ の鎖は $`(c_r, C)`$ に着き、$`C \in \mathcal{A}_{d_i}`$ である。$`r \gt c_r`$ なら、(Σ1$`_{\mathrm{mk}}`$) から $`C \in \mathcal{A}_X`$ と $`C \in \mathcal{A}_r`$ は同じである。$`C \in \mathcal{A}_r`$ なら $`(r, C)`$ があり、同じ議論ですべての $`d_i`$ で $`C \in \mathcal{A}_{d_i}`$ である。$`C \notin \mathcal{A}_r`$ で、ある $`d_i`$ で $`C \in \mathcal{A}_{d_i}`$ なら、$`(X, C)`$ からの鎖が $`(d_i, C)`$ に着くので $`C \in \mathcal{A}_X`$ となり矛盾する。

   よって $`E = \psi_{d_i}(D)`$ は $`i`$ によらない。$`r = c_r`$ の $`i = g`$ でも、$`\psi_{c_r}`$ はすべての根の行で作るので同じ値である。$`E = \psi_X(D) = \psi_r(D)`$ である。
2. 行の中の実効の父. $`i \lt g`$、$`n = (d_i, D)`$、$`n' = P(n) = (d_{i+1}, D)`$、$`\varepsilon = \mathrm{row}(n^+)`$ とする。$`\Psi^a(b)`$ で、$`n`$ の実効の出現 $`m = (d_i + w, E)`$ の $`P`$ は、$`n'`$ の実効の出現 $`m' = (\varphi_1(d_{i+1}), E)`$ である。
   - $`m^+`$ は $`n^+`$ の像で、その行は $`\sigma_{d_i}(\varepsilon)`$、父の列は $`\varphi_1(d_{i+1})`$ である。写し (b) は上がる根の行 $`C'`$ のすぐ上の $`(C', \kappa^{(1)}_{C'}]`$ にしか入らず、$`(D, \varepsilon)`$ に列 $`d_i`$ の行は無いからである（$`D = C \in \mathcal{A}_{d_i}`$ なら $`m`$ は写し (b) の一番上である）。
   - $`m'`$ はある. 1 から $`\psi_{d_{i+1}}(D) = E`$ で、$`d_{i+1} = c_r`$ のときは、列 $`c_r`$ の行 $`D`$ は根の行 $`C`$ の $`S_C`$ で $`C`$ より上には無いので、$`E`$ は $`D`$ か $`\kappa^{(1)}_D`$ で、どちらも列 $`x_0`$ の行である。
   - $`E \lt \sigma_{d_i}(\varepsilon)`$. $`D = C \in \mathcal{A}_{d_i}`$ なら、$`n`$ は marker なので $`\varepsilon = C + 1`$ で、$`\sigma_{d_i}(C + 1) = \kappa^{(1)}_C + 1 \gt E`$ である。そうでなければ $`E = \sigma_{d_i}(D) \lt \sigma_{d_i}(\varepsilon)`$ である。
   - 列 $`\varphi_1(d_{i+1})`$ に、行が $`(E, \sigma_{d_i}(\varepsilon))`$ の節点は無い。$`n'`$ は列 $`d_{i+1}`$ の行が $`\varepsilon`$ より小さい最も高い節点なので、列 $`d_{i+1}`$ に $`(D, \varepsilon)`$ の行は無い。行 $`\gamma \le D`$ の像は $`\sigma_{d_{i+1}}(\gamma) \le E`$ である。行 $`\gamma \ge \varepsilon`$ の像は $`\sigma_{d_{i+1}}(\varepsilon)`$ 以上で、$`\sigma_{d_{i+1}}(\varepsilon) = \sigma_{d_i}(\varepsilon)`$ である（$`\varepsilon`$ を動かす根の行 $`C'' \lt \varepsilon`$ は、$`(D, \varepsilon)`$ にはどちらの列の行も無いので $`C'' \le D`$、つまり $`C'' = C`$ で、1 から両方の列で同じに動く）。写し (b) の $`(C', \kappa^{(1)}_{C'}]`$（$`C' \in \mathcal{A}_{d_{i+1}}`$）は、$`C' \le D`$ なら $`E`$ 以下（$`D \in S_{C'}`$ なら $`C' = C`$ で $`\kappa^{(1)}_C \le E`$、そうでなければ $`S_{C'}`$ は $`D`$ より下）で、$`C' \gt D`$ なら $`C' \ge \varepsilon`$ で、$`\sigma_{d_i}(\varepsilon)`$ 以上にある（$`\varepsilon`$ が $`C`$ で動くなら、$`C' \gt C`$ は列 $`c_r`$ の行なので $`S_C`$ の外にあり、$`\beta^+_C`$ 以上）。
   - よって、$`m^+`$ の父（列 $`\varphi_1(d_{i+1})`$ の、行が $`\sigma_{d_i}(\varepsilon)`$ より小さい最も高い節点）は $`m'`$ で、$`P(m) = m'`$ は行 $`E`$ にある。
3. 2 をくり返すと、$`(X + w, E)`$ からの行 $`E`$ の鎖は $`(\varphi_1(d_i), E)`$（$`i = 0, \ldots, g`$）をたどって $`\varphi_1(r) = r + w`$ に着き、途中の列は $`r + w`$ より右にある。補題 10.125 から $`E = \psi_r(D)`$ は $`t'`$ の根の行なので、$`E`$ は列 $`X + w`$ で枠 $`t'`$ の上がる行で、世代の数は $`g`$ である。∎

[tools/kk-ft2a.cjs](../tools/kk-ft2a.cjs)（$`k = 0, 1`$、$`j = 1, 2`$）で、1 の一定性と、3 の鎖が $`(\varphi_1(d_i), E)`$ をたどることを数えた。本数は次のとおりで、外れは無かった。

| 標本 | $`k = 0`$、$`r = c_r`$ | $`k = 0`$、$`r \gt c_r`$ | $`k = 1`$、$`r = c_r`$ | $`k = 1`$、$`r \gt c_r`$ |
|---|---:|---:|---:|---:|
| d5 | 10888 | 3593 | 12364 | 4812 |
| d6-1 | 26478 | 15407 | 38787 | 25361 |
| 幅優先 3000 個 | 3423 | 5022 | 3423 | 5022 |

## 8. (FT2$`_{\mathrm{mk}}`$) の後半

**補題 10.130**（(FT2″$`_{\mathrm{mk}}`$) の帰着）. (A) の場合で、$`r = c_r`$ なら (FT2″$`_{\mathrm{mk}}`$) が成り立つ。$`r \gt c_r`$ なら、(RC$`_{\mathrm{mk}}`$) から (FT2″$`_{\mathrm{mk}}`$) が出る。とくに (FT2b$`_{\mathrm{mk}}`$) も成り立つ。

証明. $`E`$ を、$`M(\Psi^a(b))`$ の列 $`X + w`$ で枠 $`t'`$ の上がる行とし、$`(X + w, E)`$ からの行 $`E`$ の $`P`$ の鎖を $`m_0, m_1, \ldots, m_h`$ とする。鎖は根の列 $`r + w`$ に着き、列は減るので、$`m_i`$ の列は $`r + w \ge x_0`$ 以上で、$`c_i + w`$（$`c_0 = X \gt c_1 \gt \cdots \gt c_h = r`$、どれも $`c_r`$ 以上）と書ける。補題 10.125 から、$`E`$ は $`t`$ の根の行 $`D \le \varrho`$ の $`\psi_r(D)`$ か、ある $`C \in \mathcal{A}_r`$ の $`(C, \kappa^{(1)}_C)`$ の行である。$`C \le E \in S_C`$ となる $`a`$ の根の行を $`C`$ とする（あれば。前者の場合は $`D`$ の帯の根の行でもある）。

列 $`c_i + w`$ の $`S_C`$ の中で $`C`$ 以上の行は、11-ss の補題 10.20 から次のとおりである（ほかの帯の写し (b) は $`S_C`$ のこの部分に入らない）。$`C \notin \mathcal{A}_{c_i}`$ なら、列 $`c_i`$ の行の動かない像だけである。$`C \in \mathcal{A}_{c_i}`$ なら、$`C`$ の像（marker の節点）、写し (b) の $`(C, \kappa^{(1)}_C]`$、行 $`\gamma \gt C`$ の像 $`\kappa^{(1)}_C + (-C + \gamma)`$ である。

1. $`C \in \mathcal{A}_{c_{i+1}}`$ なら $`C \in \mathcal{A}_{c_i}`$ である（$`i \lt h`$。$`c_h = c_r`$ のときは $`\mathcal{A}_{c_r}`$ をすべての根の行とする）. $`C \notin \mathcal{A}_{c_i}`$ とすると、$`m_i`$ は $`n_i = (c_i, E)`$ の像で、$`E`$ は上がる根の行でないので、$`m_i^+`$ は $`n_i^+`$ の像である。その父の列は $`\varphi_1(\mathrm{col}\,P(n_i))`$ で、これが $`c_{i+1} + w \ge x_0`$ なので、$`\mathrm{col}\,P(n_i) = c_{i+1}`$ である。$`(c_{i+1}, C)`$ があり、$`C \le E \lt \mathrm{row}(n_i^+)`$ なので、$`P(n_i)`$ の行は $`C`$ 以上である。`P_rowShadow` から、$`(c_i, C)`$ からの行 $`C`$ の鎖は $`(c_{i+1}, C)`$ に着き、これは marker なので $`C \in \mathcal{A}_{c_i}`$ となり、矛盾する。
2. 一定性. $`C \in \mathcal{A}_r`$ なら、1 を $`i = h - 1, \ldots, 0`$ と使って、すべての $`i`$ で $`C \in \mathcal{A}_{c_i}`$ である。$`C \notin \mathcal{A}_r`$ なら $`r \gt c_r`$ で、(RC$`_{\mathrm{mk}}`$) から $`C \notin \mathcal{A}_X`$ であり、ある $`i`$ で $`C \in \mathcal{A}_{c_i}`$ なら 1 から $`C \in \mathcal{A}_X`$ となるので、すべての $`i`$ で $`C \notin \mathcal{A}_{c_i}`$ である。
3. $`E \in (C, \kappa^{(1)}_C)`$、$`C \in \mathcal{A}_r`$ の場合. 2 から $`C \in \mathcal{A}_X`$ で、$`E`$ は写し (b) の開区間の行である。これが (FT2″$`_{\mathrm{mk}}`$) の結論である。
4. $`E = \psi_r(D)`$ の場合. 2 から、どの $`i`$ でも $`m_i`$ は $`(c_i, D)`$ の実効の出現である。実際、$`C \in \mathcal{A}_{c_i}`$ なら、$`D \gt C`$ のとき $`E = \kappa^{(1)}_C + (-C + D)`$ は $`(c_i, D)`$ の像の行で、$`D = C`$ のとき $`E = \kappa^{(1)}_C`$ は $`(c_i, C)`$ の写し (b) の一番上である。$`C \notin \mathcal{A}_{c_i}`$ か $`C`$ が無ければ、$`E = D`$ は $`(c_i, D)`$ の動かない像の行である（$`c_h = c_r`$ のときは、$`(c_r, D)`$ は根の列の行）。とくに $`(c_i, D)`$ がある。$`i \lt h`$、$`n_i = (c_i, D)`$ とすると、$`m_i^+`$ は $`n_i^+`$ の像なので、1 と同じく $`\mathrm{col}\,P(n_i) = c_{i+1}`$ である。$`(c_{i+1}, D)`$ があり $`D \lt \mathrm{row}(n_i^+)`$ なので、$`P(n_i)`$ の行は $`D`$ 以上で、$`P`$ は行を増やさないので $`P(n_i) = (c_{i+1}, D)`$ である。よって $`M(b)`$ の $`(X, D)`$ からの行 $`D`$ の鎖は $`(r, D)`$ に着き、$`D \in \mathrm{Asc}^t_{\mathrm{mk}}(X)`$、$`E = \psi_X(D)`$ である。

したがって、$`\psi(D)`$（$`D \in \mathrm{Asc}^t_{\mathrm{mk}}(X)`$）の形でない上がる行は 3 の場合で、写し (b) の開区間 $`(C, \kappa^{(1)}_C)`$（$`C \in \mathrm{Asc}^a_{\mathrm{mk}}(X)`$）の行である。∎

[tools/kk-ft2b.cjs](../tools/kk-ft2b.cjs)（$`k = 0, 1`$、$`j = 1, 2`$）で、枠 $`t'`$ の上がる行を数えた。$`\psi(D)`$ の形の行の本数は補題 10.129 の表と同じで、ほかの行の本数は次のとおりである。

| 標本 | $`k = 0`$、$`r = c_r`$ | $`k = 0`$、$`r \gt c_r`$ | $`k = 1`$、$`r = c_r`$ | $`k = 1`$、$`r \gt c_r`$ |
|---|---:|---:|---:|---:|
| d5 | 1476 | 1219 | 1476 | 1219 |
| d6-1 | 14879 | 14041 | 22583 | 17092 |
| 幅優先 3000 個 | 0 | 0 | 0 | 0 |

ほかの行はどれも、鎖のすべての節点（$`r = c_r`$ のときの最後の列 $`x_0`$ を除く）が写し (b) の節点で、行は $`C \in \mathrm{Asc}^a_{\mathrm{mk}}(X)`$ の開区間 $`(C, \kappa^{(1)}_C)`$ にあった。

## 9. まとめ

18-mkleaf §4 の (A) の場合の葉は、次のとおりになる。

| 葉 | 状態 |
|---|---|
| (F$`_{\mathrm{mk}}`$) | 証明済み（13-tie §8、18-mkleaf の補題 10.95、補題 10.123） |
| (T1$`_{\mathrm{mk}}`$)、(Σ3$`_{\mathrm{mk}}`$) | 証明済み（補題 10.125） |
| (T2$`_{\mathrm{mk}}`$)、(Σ5$`_{\mathrm{mk}}`$) | 証明済み（補題 10.126） |
| (T3$`_{\mathrm{mk}}`$) | 証明済み（18-mkleaf §3） |
| (FT1$`_{\mathrm{mk}}`$) | (RC$`_{\mathrm{mk}}`$) から（補題 10.128） |
| (FT2a$`_{\mathrm{mk}}`$) | (Σ1$`_{\mathrm{mk}}`$) から（補題 10.129） |
| (FT2″$`_{\mathrm{mk}}`$)、(FT2b$`_{\mathrm{mk}}`$) | (RC$`_{\mathrm{mk}}`$) から（補題 10.130） |
| (Σ1$`_{\mathrm{mk}}`$)、(Σ2$`_{\mathrm{mk}}`$) | (RC$`_{\mathrm{mk}}`$) から（18-mkleaf の補題 10.78） |
| (Σ4$`_{\mathrm{mk}}`$) | (FT2″$`_{\mathrm{mk}}`$) から（補題 10.127） |
| (RC$`_{\mathrm{mk}}`$) | (JP$`_0`$) から（[26-jp.md](26-jp.md) の補題 10.132、10.133、10.136、10.137、系 10.138）。$`r = c_r`$ では明らか |
| (JP$`_0`$) | 数値（26-jp §3）。種 $`W_0`$ に帰着（26-jp の系 10.135） |

$`r = c_r`$ の組では、上の葉はどれも (RC$`_{\mathrm{mk}}`$) を使わずに成り立つ。よって (A) の場合に残る葉は、$`r \gt c_r`$ の (RC$`_{\mathrm{mk}}`$) だけで、26-jp で種 $`W_0`$ での (JP$`_0`$) に帰着した。
