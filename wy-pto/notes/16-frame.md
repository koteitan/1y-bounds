# 枠の根の行と水準

調べた日は 2026-12-15 である。[15-band.md](15-band.md) の続きで、数式の量のため別のファイルに分けた。記号は [14-tp.md](14-tp.md) と 15-band §1 に従う（$`S_D = [\beta_D, \beta_D + \omega^{L_D - 1})`$、$`\kappa^f_D`$、$`\mathcal{K}_f`$、$`\sigma_{\mathcal{A}}`$、$`\bar\sigma_{\mathcal{A}}`$、(Σ1)–(Σ5)、(Σ1b)、補題 10.41–10.47）。

**訂正（2026-12-16、[17-ud.md](17-ud.md)）**：このノートが扱う公式の規則の (A) は、種 $`(1,7)`$ の公式の標準形 $`z = (1,6,2,7,24,6,18,41,19,6)`$ で外れる（外れる葉は 14-tp の (FT2′)）。17-ud の系 10.64 の道筋では、公式の規則の (A) は使わない。

ここでは、(T1)、(T2)、(Σ3)–(Σ5) を、$`t`$ と $`t'`$ の枠の次の対応 (F) と、(FT2″) に帰着する。節点とその行を同じ文字で書く。$`M(a)`$ の列 $`c`$ について $`\mathcal{A}_c = \mathrm{Asc}^z_{\mathrm{off}}(c)`$、$`\sigma_c = \sigma_{\mathcal{A}_c}`$、$`\psi_c = \bar\sigma_{\mathcal{A}_c}`$ とする（$`\psi_c`$ は列 $`c`$ の行の実効の出現の行）。

> (F) (A) の場合で、$`\rho_{t'} = \psi_r(\rho_t)`$、$`q_{t'} = \psi_x(q_t)`$、$`\mathrm{jump}(\rho_{t'}, q_{t'}) = \mathrm{jump}(\rho_t, q_t)`$ である。

jump は omegay.cjs の関数で、新しい節点の行は、すぐ下の節点の行 $`\alpha`$ と父の行 $`\beta`$ から $`\alpha + \omega^{\mathrm{jump}(\beta, \alpha)}`$ である。(F) は、12-leaves §7 の「(A) の枠」の対応に jump の一致を加えたものである。記号. 行 $`\alpha \ne \beta`$ について、Cantor 標準形の係数が違う最も大きい指数を $`\mathrm{hd}(\alpha, \beta)`$ と書く（$`\alpha \lt \beta`$ なら $`-\alpha + \beta`$ の最高の指数）。$`\alpha \ne \beta`$ なら $`\mathrm{jump}(\alpha, \beta) = \mathrm{hd}(\alpha, \beta) + 1`$、$`\alpha = \beta`$ なら 0 である。行 $`\gamma`$ の $`k`$ 次より下の係数を 0 にしたものを $`\gamma_{\ge k}`$ とし、$`B_k(\gamma) = [\gamma_{\ge k}, \gamma_{\ge k} + \omega^k)`$ とする（$`\gamma`$ を含む水準 $`k + 1`$ の区間）。根の行 $`D`$ について $`\beta^+_D = \beta_D + \omega^{L_D - 1}`$ とする。次の 3 つは定義からすぐ出る。

- (H1) $`\alpha \lt \beta \lt \gamma`$ なら $`\mathrm{hd}(\alpha, \gamma) = \max(\mathrm{hd}(\alpha, \beta), \mathrm{hd}(\beta, \gamma))`$ である（$`\alpha \lt \beta`$ なら、指数 $`\mathrm{hd}(\alpha, \beta)`$ で $`\alpha`$ の係数の方が小さい）。
- (H2) $`\xi \ne \xi'`$ なら $`\mathrm{hd}(\alpha + \xi, \alpha + \xi') = \mathrm{hd}(\xi, \xi')`$ である（$`\alpha + \xi`$ の係数は、$`\xi`$ の最高の指数より上では $`\alpha`$ の係数、そこでは和、下では $`\xi`$ の係数である。$`\xi = 0`$ でもよい）。
- (H3) $`\gamma \in B_k(\alpha)`$ は $`\gamma_{\ge k} = \alpha_{\ge k}`$ と同じである。$`\gamma \in B_k(\alpha)`$、$`\gamma' \notin B_k(\alpha)`$ なら、$`\mathrm{hd}(\gamma, \gamma') = \mathrm{hd}(\alpha_{\ge k}, \gamma'_{\ge k}) \ge k`$ で、これは $`\gamma`$ によらない。

**補題 10.48**（根の水準の式）. 枠 $`f`$ の根の列の行の集まりを $`\mathcal{R}_f`$ とする。$`\mathcal{R}_f`$ の行 $`D \lt \tau(f)`$ について、$`\mathcal{R}_f`$ で $`D`$ の次に高い行を $`D^+`$ とし（無ければ $`\mathrm{hd}(D, D^+) = \infty`$）、

```math
N_f(D) = \min(\mathrm{hd}(D, D^+), \mathrm{hd}(D, \tau(f)))
```

とする。$`D`$ が $`f`$ の根の行であることは $`N_f(D) \ge 1`$ と同じで、そのとき $`L_D = N_f(D) + 1`$ である。

証明. 11-ss §6.1 から、$`D`$ を含む水準 $`k + 1`$ の帯は $`B_k(D)`$ で、$`S_D`$ は、$`B_k(D) \subseteq [0, \tau(f))`$ で $`D`$ が $`\mathcal{R}_f \cap B_k(D)`$ の最大となる $`k \ge 1`$ のうち最大のものの $`B_k(D)`$ である（そのような $`k`$ が無ければ根の行でない）。$`\gamma \gt D`$ が $`B_k(D)`$ に入ることは、(H3) から $`\mathrm{hd}(D, \gamma) \lt k`$ と同じである。$`B_k(D)`$ は区間なので、$`D`$ より高い $`\mathcal{R}_f`$ の行を含めば $`D^+`$ も含む。よって $`D`$ が最大であることは $`\mathrm{hd}(D, D^+) \ge k`$ と同じである。また $`D \lt \tau(f)`$ なので、$`B_k(D) \subseteq [0, \tau(f))`$ は $`\tau(f) \notin B_k(D)`$、つまり $`\mathrm{hd}(D, \tau(f)) \ge k`$ と同じである。よって条件を満たす $`k`$ は $`1 \le k \le N_f(D)`$ で、最大は $`N_f(D)`$ である。∎

**補題 10.49**（切った列の枠の根の行）. $`t = a{\uparrow}x`$ の枠で $`J = \mathrm{jump}(\rho_t, q_t)`$ とする。$`\mathcal{R}_t`$ の行のうち $`\tau(t)`$ より下のものは、$`\rho_t`$ 以下のものである。$`D \in \mathcal{R}_t`$、$`D \lt \rho_t`$ なら、$`D^+ \le \rho_t`$、$`N_t(D) = \mathrm{hd}(D, D^+)`$ である。また $`N_t(\rho_t) = J`$ である。$`t'`$ と $`z`$ の枠でも同じである（証明は、頂上の節点の父 $`\rho_f`$ とそのすぐ下の節点 $`q_f`$ しか使わない）。

証明. 組み立てから $`\tau(t) = q_t + \omega^J`$ である。`root_index_le`（`OmegaY/Official/Recon/CutPredFloor.lean`）から、列 $`r`$ の行が $`\tau(t)`$ より下の節点の行は $`\rho_t`$ 以下である。$`P(q_t) = \rho_t`$ で $`P`$ は行を増やさないので、$`\rho_t \le q_t \lt \tau(t)`$ である。$`\rho_t = q_t`$ なら $`J = 0`$、$`\tau(t) = \rho_t + 1`$ で、$`\mathrm{hd}(\rho_t, \tau(t)) = 0`$ である。$`\rho_t \lt q_t`$ なら $`J = \mathrm{hd}(\rho_t, q_t) + 1`$ で、$`\tau(t)`$ は $`q_t`$ の $`J`$ 次の係数に 1 を足し、それより下を 0 にしたものである。$`\rho_t`$ と $`q_t`$ は $`J`$ 次以上で同じなので、$`\mathrm{hd}(\rho_t, \tau(t)) = J`$ である。どちらでも $`\mathrm{hd}(\rho_t, \tau(t)) = J`$ で、$`\rho_t^+`$ は（あれば）$`\tau(t)`$ 以上なので、(H1) から $`\mathrm{hd}(\rho_t, \rho_t^+) \ge J`$、$`N_t(\rho_t) = J`$ である。$`D \lt \rho_t`$ なら $`D \lt D^+ \le \rho_t \lt \tau(t)`$ で、(H1) から $`\mathrm{hd}(D, \tau(t)) \ge \mathrm{hd}(D, \rho_t) \ge \mathrm{hd}(D, D^+)`$ なので、$`N_t(D) = \mathrm{hd}(D, D^+)`$ である。∎

補題 10.48 と合わせると、$`t`$ の根の行は、$`\mathrm{hd}(D, D^+) \ge 1`$ となる $`D \lt \rho_t`$（水準 $`\mathrm{hd}(D, D^+) + 1`$）と、$`J \ge 1`$ のときの $`\rho_t`$（水準 $`J + 1`$）である。

**補題 10.50**（境界の列の行）. 枠 $`f`$ の境界の列の行 $`\gamma \le q_f`$ で、根の列の行でないものについて、$`C = \max(\mathcal{R}_f \cap [0, \gamma))`$ は $`f`$ の根の行で、$`\gamma \in (C, \kappa^f_C]`$ である。また、根の行 $`C`$ について $`C \lt q_f`$ で、$`C + 1`$ は境界の列の行である。

証明. どの列も行 0 の節点を持つので $`C`$ はある。$`C \lt \gamma \le q_f \lt \tau(f)`$ なので、補題 10.49 から $`C \le \rho_f`$ である。$`C \lt \rho_f`$ とする。$`C^+`$ は $`\gamma`$ より上にある。組み立てから $`C^+ = C + \omega^j = C_{\ge j} + \omega^j`$（$`j`$ はその節点を置いたときの jump）なので、$`\mathrm{hd}(C, C^+) = j`$ で、$`(C, C^+) \subseteq B_j(C)`$ である。$`\gamma \in (C, C^+)`$ なので $`j \ge 1`$ で、補題 10.48、10.49 から $`C`$ は水準 $`j + 1`$ の根の行、$`S_C = B_j(C) \ni \gamma`$ である。$`C = \rho_f`$ なら、$`\rho_f \lt \gamma \le q_f`$ から $`J = \mathrm{hd}(\rho_f, q_f) + 1 \ge 1`$ で、$`\rho_f`$ は根の行、$`S_{\rho_f} = B_J(\rho_f)`$ である。(H1) から $`\mathrm{hd}(\rho_f, \gamma) \le \mathrm{hd}(\rho_f, q_f) \lt J`$ なので、$`\gamma \in S_{\rho_f}`$ である。どちらでも $`\gamma`$ は $`\mathcal{K}_f \cap S_C`$ の行なので $`\gamma \le \kappa^f_C`$ である。

後半. 根の行 $`C`$ は $`\rho_f`$ 以下で、$`C = q_f`$ なら $`C = \rho_f = q_f`$、$`J = 0`$ となり根の行でない。補題 10.19 (i) の証明（`P_rowShadow`）から、境界の列の行 $`C`$ の節点からの $`P`$ の道は行 $`C`$ の中で根の列に着くので、その節点の $`P`$ は行 $`C`$ にあり、すぐ上の節点の行は $`C + \omega^0 = C + 1`$ である。∎

$`f = z`$ のとき、補題 10.50 は「$`M(z)`$ の列 $`x_0`$ の行で $`\tau(z)`$ より下のもののうち、列 $`c_r`$ の行でないものは、ある根の行 $`C`$ の $`(C, \kappa^{(1)}_C]`$ に入る」ことである。これを (B₁) と呼ぶ。

**補題 10.51**（(Σ3) と (T1) の帰着）. (A) の場合で (F) を仮定する。$`\mathcal{R}_t`$ の行 $`D \le \rho_t`$ について、$`D`$ が $`t`$ の根の行であることと、$`\psi_r(D)`$ が $`t'`$ の根の行であることは同じで、そのとき $`L_{\psi_r(D)} = L_D`$ である。$`t'`$ の根の行で $`\psi_r(D)`$（$`D \in \mathcal{R}_t`$）の形でないものは、どれも、ある $`C \in \mathcal{A}_r`$ の $`(C, \kappa^{(1)}_C)`$ の行（$`z`$ の写し (b) の行）である。

証明. $`\mathcal{R}_t`$ は $`M(a)`$ の列 $`r`$ の行の集まりで、$`\mathcal{R}_{t'}`$ は $`M(u)`$ の列 $`r + w`$ の行の集まりである（どちらも切る列より左）。$`\mathcal{A} = \mathcal{A}_r`$、$`\sigma = \sigma_r`$、$`\psi = \psi_r`$ と略す。$`\gamma \le \sigma(\gamma) \le \psi(\gamma)`$ で、$`\sigma`$ と $`\psi`$ は狭義単調増加である（補題 10.41 (iv)。$`\psi`$ も同じ証明）。補題 10.41 (ii) から、$`\sigma(\gamma) \ne \psi(\gamma)`$ となるのは $`\gamma \in \mathcal{A}`$ のときだけで、そのとき $`\sigma(\gamma) = \gamma`$ である。次の 3 つを使う。

- (a) $`\mathcal{A} \subseteq \mathcal{R}_t`$。$`r = c_r`$ なら根の行は列 $`c_r`$ の行で、$`r \gt c_r`$ なら補題 10.46 の証明と同じく $`(r, C)`$ がある。
- (b) $`\gamma \in \mathcal{R}_t`$ なら $`\sigma(\gamma) \in \mathcal{R}_{t'}`$ で、$`C \in \mathcal{A}`$ なら $`\psi(C) = \kappa^{(1)}_C \in \mathcal{R}_{t'}`$ である。
- (c) $`\mathcal{R}_{t'} \subseteq \sigma(\mathcal{R}_t) \cup \bigcup_{C \in \mathcal{A}} (C, \kappa^{(1)}_C]`$ である。

$`r \gt c_r`$ なら、(b)、(c) は補題 10.28 の (a)、(b) である（$`\kappa^{(1)}_C \in \mathcal{K}_z`$ のはみ出しは 0）。$`r = c_r`$ なら、12-leaves §5 の最初の項目から、$`\mathcal{R}_{t'}`$ は $`\mathcal{K}_z`$ と、列 $`c_r`$ の行で $`\tau(z)`$ 以上のものの和である。根の行 $`C`$ は $`S_C`$ の中で列 $`c_r`$ の最も高い行なので、列 $`c_r`$ の行 $`\gamma`$ について $`\sigma(\gamma) = \gamma`$ である。よって (b) は補題 10.19 (i) から、(c) は (B₁)（補題 10.50）から出る。

$`D \in \mathcal{R}_t`$、$`D \lt \rho_t`$ とし、$`D^+`$ を補題 10.49 のものとする。$`\mathcal{R}_{t'}`$ で $`\psi(D)`$ の次に高い行が、次の $`E`$ であることを示す。

- 場合 1：$`C \le D \in S_C`$ となる $`C \in \mathcal{A}`$ が無い。$`\psi(D) = D`$、$`E = D^+`$ とする。
- 場合 2：そのような $`C`$ がある（補題 10.41 (ii) から 1 つ）。$`\psi(D) = \kappa^{(1)}_C + (-C + D)`$ である。$`D^+ \in S_C`$ なら $`E = \kappa^{(1)}_C + (-C + D^+)`$、そうでなければ $`E = D^+`$ とする。

まず $`E = \sigma(D^+) \in \mathcal{R}_{t'}`$ である。場合 2 で $`D^+ \in S_C`$ なら、$`C \lt D^+`$ なのでこれは $`\sigma`$ の定義である。ほかの場合、$`C'' \lt D^+ \in S_{C''}`$ となる $`C'' \in \mathcal{A}`$ があるとすると、(a) から $`C'' \le D`$ で、区間 $`S_{C''}`$ は $`D`$ を含む。場合 1 ではこれは起こらない。場合 2 では補題 10.41 (ii) から $`C'' = C`$ で、$`D^+ \notin S_C`$ に反する。よって $`\sigma(D^+) = D^+`$ で、(b) から $`\mathcal{R}_{t'}`$ に入る。

次に、$`\mathcal{R}_{t'}`$ の行 $`\gamma' \in (\psi(D), E)`$ は無い。(c) から、$`\gamma' = \sigma(\gamma)`$（$`\gamma \in \mathcal{R}_t`$）か、$`\gamma' \in (C', \kappa^{(1)}_{C'}]`$（$`C' \in \mathcal{A}`$）である。前者では、$`\gamma \le D`$ なら $`\sigma(\gamma) \le \psi(\gamma) \le \psi(D)`$、$`\gamma \ge D^+`$ なら $`\sigma(\gamma) \ge \sigma(D^+) = E`$ である。後者では (a) から $`C' \in \mathcal{R}_t`$ である。$`C' \le D`$ なら $`\gamma' \le \kappa^{(1)}_{C'} = \psi(C') \le \psi(D)`$ である。$`C' \ge D^+`$ なら $`\gamma' \gt C' \ge D^+`$ で、$`E = D^+`$ の場合は矛盾する。場合 2 で $`D^+ \in S_C`$ なら、$`C' \gt C`$ は列 $`c_r`$ の行なので $`S_C`$ に入らず、$`\gamma' \gt C' \ge \beta^+_C \gt E`$ である（補題 10.41 (iii) から $`E \in S_C`$）。

よって次の行は $`E`$ で、$`\mathrm{hd}(\psi(D), E) = \mathrm{hd}(D, D^+)`$ である。場合 1 では明らかである。場合 2 で $`D^+ \in S_C`$ なら、(H2) を 2 回使うと $`\mathrm{hd}(\psi(D), E) = \mathrm{hd}(-C + D, -C + D^+) = \mathrm{hd}(D, D^+)`$ である。場合 2 で $`D^+ \notin S_C`$ なら、$`D, \psi(D) \in S_C`$ なので (H3) から出る。

(F) から $`\psi(\rho_t) = \rho_{t'}`$ で、$`\psi(D) \lt \rho_{t'}`$ である。補題 10.49（$`t'`$）から $`N_{t'}(\psi(D)) = \mathrm{hd}(\psi(D), E) = N_t(D)`$ で、(F) から $`N_{t'}(\rho_{t'}) = \mathrm{jump}(\rho_{t'}, q_{t'}) = N_t(\rho_t)`$ である。補題 10.48 から前半が出る。

後半. $`E'`$ を、$`\psi(D)`$（$`D \in \mathcal{R}_t`$）の形でない $`t'`$ の根の行とする。補題 10.49 から $`E' \lt \rho_{t'}`$ である。(c) と上の $`\sigma`$、$`\psi`$ の性質から、$`E' = C`$ か $`E' \in (C, \kappa^{(1)}_C)`$（$`C \in \mathcal{A}`$）である。$`E' = C`$ とし、$`C + 1 \in \mathcal{R}_{t'}`$ を示す。そうすれば、補題 10.49 から $`N_{t'}(C) = 0`$ となり、$`C`$ は $`t'`$ の根の行でない。$`r = c_r`$ なら、$`\mathcal{R}_{t'} \supseteq \mathcal{K}_z`$ で、補題 10.50（$`f = z`$）から $`C + 1 \in \mathcal{K}_z`$ である。$`r \gt c_r`$ なら世代 $`g^z(r, C)`$ は 1 以上である。$`C \in \mathcal{K}_z`$、$`C \lt \kappa^{(1)}_C`$（補題 10.19 (i)、(ii)）なので、$`C + 1 \le \kappa^{(1)}_C`$ で、$`C + 1`$ のはみ出しは 1 以下である。補題 10.28 (b) から $`C + 1 \in \mathcal{R}_{t'}`$ である。∎

**補題 10.52**（(T2) と (Σ5) の帰着）. 補題 10.51 の仮定のもとで、$`t`$ の根の行 $`D`$ について、次が成り立つ。

- $`z`$ の根の行 $`C \le D \in S_C`$ があれば、$`C \in \mathcal{A}_r`$ と $`C \in \mathcal{A}_x`$ は同じである。よって $`\psi_r(D) = \psi_x(D)`$ で、これを $`\psi(D)`$ と書く。以下、$`C`$ があっても $`C \notin \mathcal{A}_x`$ なら、$`\psi(D) = D`$ で、「$`C`$ が無い」場合と同じに扱う（証明の 1 で $`\gamma`$ を動かす $`C' \in \mathcal{A}_x`$ は $`C`$ なので、そのとき $`\gamma`$ は動かない）。
- $`\chi(\gamma) = \psi(D) + (-D + \gamma)`$ とすると、$`\chi`$ は $`\mathcal{K}_t \cap S_D \cap [D, \infty)`$ を $`\mathcal{K}_{t'} \cap S_{\psi(D)} \cap [\psi(D), \infty)`$ の上に移し、前者の上で $`\chi = \psi_x`$ である。

とくに $`\kappa^{t'}_{\psi(D)} = \psi_x(\kappa^t_D)`$（(T2)）で、(Σ5) が成り立つ。

証明. 1 つ目は補題 10.56 (a)、(c) から出る（$`C \in \mathcal{A}_r`$ なら $`(r, Z_C)`$ があり、(a) から $`C \in \mathcal{A}_x`$ である。$`C \in \mathcal{A}_x`$ なら $`C \le D \le \mathrm{row}(q_t)`$ なので、(c) から $`C \in \mathcal{A}_r`$ である。$`r = c_r`$ なら両方とも成り立つ）。$`\mathcal{X}`$、$`\mathcal{X}'`$ を $`M(a)`$ の列 $`x`$、$`M(u)`$ の列 $`x + w`$ の行の集まりとし、$`q = q_t`$、$`q' = q_{t'}`$ とする。06-k1 の補題 4.1（補題 10.47 の証明の始めと (T3)）から $`\mathcal{K}_t = \mathcal{X} \cap [0, q]`$、$`\mathcal{K}_{t'} = \mathcal{X}' \cap [0, q']`$ で、(F) から $`q' = \psi_x(q)`$ である。$`x \gt c_r`$ なので、補題 10.51 の証明と同じく、補題 10.28 から次の (b′)、(c′) が出る。

- (a′) $`C' \in \mathcal{A}_x`$、$`C' \le q`$ なら $`C' \in \mathcal{R}_t`$ である。補題 10.46 の証明と同じく $`(x, C')`$ があり、補題 10.56 (c) から $`C' \in \mathcal{A}_r`$ で、補題 10.46 の証明と同じく $`C'`$ は列 $`r`$ の行である（$`r = c_r`$ なら $`C'`$ はもともと列 $`c_r`$ の行）。
- (b′) $`\psi_x(\mathcal{X}) \subseteq \mathcal{X}'`$ である。
- (c′) $`\mathcal{X}'`$ の行は、$`\psi_x(\gamma)`$（$`\gamma \in \mathcal{X}`$）か、ある $`C' \in \mathcal{A}_x`$ の $`[C', \kappa^{(1)}_{C'})`$ の行である。
- (d′) $`C' \in \mathcal{A}_x`$ は $`(q, q']`$ に入らない。$`q \lt C' \le q'`$ とすると $`\psi_x(q) \ne q`$ なので、$`C''' \le q \in S_{C'''}`$ となる $`C''' \in \mathcal{A}_x`$ があり、$`\psi_x(q) \in S_{C'''}`$ である。すると $`C' \in (C''', \psi_x(q)] \subseteq S_{C'''}`$ は $`S_{C'''}`$ の中で $`C'''`$ より高い列 $`c_r`$ の行で、矛盾する。

$`L = L_D`$ とする。補題 10.51 から $`L_{\psi(D)} = L`$ で、補題 10.41 (i) から、$`\chi`$ は $`S_D \cap [D, \infty) = \lbrace D + \zeta : \zeta \lt \omega^{L-1} \rbrace`$ を $`S_{\psi(D)} \cap [\psi(D), \infty)`$ の上に、順序を保って移す。$`C`$ が無ければ $`S_{\psi(D)} = S_D`$ である。$`C`$ があって $`S_C \subsetneq S_D`$ なら、$`\psi(D) \in S_C \subseteq S_D`$ から $`S_{\psi(D)} = S_D`$ である。$`C`$ があって $`S_D \subseteq S_C`$ なら、$`L \le L_C`$ と $`\psi(D) \in S_C`$ から $`S_{\psi(D)} \subseteq S_C`$ である。

1. $`\gamma \in S_D \cap [D, q]`$ なら $`\psi_x(\gamma) = \chi(\gamma)`$ である。$`C' \le \gamma \in S_{C'}`$ となる $`C' \in \mathcal{A}_x`$ があるとする。(a′) から $`C' \in \mathcal{R}_t`$ で、$`C' \gt D`$ なら $`C' \in (D, \gamma] \subseteq S_D`$ は $`D`$ が根の行であることに反する。よって $`C' \le D \le \gamma`$ で $`D \in S_{C'}`$ となり、$`C' = C`$ である。したがって $`\gamma`$ が動くのは、$`C`$ があって $`\gamma \in S_C`$ のときだけで、そのとき $`\psi_x(\gamma) = \kappa^{(1)}_C + (-C + D) + (-D + \gamma) = \chi(\gamma)`$ である。$`C`$ が無ければ $`\chi(\gamma) = \gamma`$ である。$`C`$ があって $`\gamma \notin S_C`$ なら、$`S_C \subsetneq S_D`$、$`\gamma \ge \beta^+_C`$ である。$`D = \beta_C + \xi`$、$`\psi(D) = \beta_C + \xi'`$（$`\xi, \xi' \lt \omega^{L_C - 1}`$）、$`\zeta = -D + \gamma`$ とすると、$`\xi + \zeta \ge \omega^{L_C - 1}`$ から $`\zeta`$ の最高の指数は $`L_C - 1`$ 以上で、$`\chi(\gamma) = \beta_C + \xi' + \zeta = \beta_C + \zeta = \beta_C + \xi + \zeta = \gamma`$ である。
2. 前者から後者へ. $`\gamma \in \mathcal{K}_t \cap S_D \cap [D, \infty)`$ なら、1 から $`\chi(\gamma) = \psi_x(\gamma)`$ で、(b′) から $`\mathcal{X}'`$ の行、単調性から $`\psi_x(q) = q'`$ 以下で、$`\mathcal{K}_{t'}`$ に入る。
3. 後者から前者へ. $`\gamma' \in \mathcal{K}_{t'} \cap S_{\psi(D)} \cap [\psi(D), \infty)`$ とする。まず、$`\gamma' \in [C', \kappa^{(1)}_{C'})`$ となる $`C' \in \mathcal{A}_x`$ は無い。あるとすると、(d′) と $`C' \le \gamma' \le q'`$ から $`C' \le q`$ で、(a′) から $`C' \in \mathcal{R}_t`$ である。$`\psi_x(C') = \kappa^{(1)}_{C'} \gt \gamma' \ge \psi_x(D)`$ から $`C' \gt D`$ なので、$`C' \notin S_D`$、$`C' \ge \beta^+_D`$ である。$`S_{\psi(D)} = S_D`$ なら、$`\gamma' \ge C'`$ が $`\gamma' \in S_D`$ に反する。そうでなければ $`S_{\psi(D)} \subseteq S_C`$ で、$`C' \in (C, \gamma'] \subseteq S_C`$ は $`S_C`$ の中で $`C`$ より高い列 $`c_r`$ の行で、矛盾する。よって (c′) から $`\gamma' = \psi_x(\gamma)`$（$`\gamma \in \mathcal{X}`$）で、単調性から $`D \le \gamma \le q`$ である。$`\gamma \ge \beta^+_D`$ とする。$`S_{\psi(D)} = S_D`$ なら $`\psi_x(\gamma) \ge \gamma`$ は $`S_D`$ の外にある。そうでなければ、$`\gamma \in S_C`$ なら $`\psi_x(\gamma) = \psi(D) + (-D + \gamma)`$、$`-D + \gamma \ge \omega^{L-1}`$ で、補題 10.41 (i) から $`S_{\psi(D)}`$ の外にある。$`\gamma \notin S_C`$ なら $`\psi_x(\gamma) \ge \gamma \ge \beta^+_C`$ で、$`S_C`$ の外にある。どれも矛盾なので $`\gamma \in \mathcal{K}_t \cap S_D \cap [D, \infty)`$ で、1 から $`\gamma' = \chi(\gamma)`$ である。

$`\kappa^t_D \ge D`$、$`\kappa^{t'}_{\psi(D)} \ge \psi(D)`$ なので、$`\kappa^{t'}_{\psi(D)} = \chi(\kappa^t_D) = \psi_x(\kappa^t_D)`$ である。(Σ5) は、この対応を $`[D, \kappa^t_D]`$ に制限したものである。∎

**補題 10.53**（jump の一致）. (A) の場合で、(F) の 1 つ目と 2 つ目を仮定すると、(F) の 3 つ目が成り立つ。

証明. $`\rho = \rho_t`$、$`q = q_t`$ とする。補題 10.49 の証明から $`\rho \le q \lt \tau(t)`$、$`\rho_{t'} \le q_{t'}`$ である。補題 10.52 の証明の (a′) は、補題 10.56 (c) から仮定なしで出る。

1. $`q`$ が $`\psi_x`$ で動くとき. $`C' \le q \in S_{C'}`$ となる $`C' \in \mathcal{A}_x`$ を取る。(a′) とその証明から $`C' \in \mathcal{R}_t \cap \mathcal{A}_r`$ で、`root_index_le` から $`C' \le \rho`$ である。区間 $`S_{C'}`$ は $`\rho`$ を含むので、$`\rho`$ も $`\psi_r`$ で $`C'`$ により動く。(H2) から $`\mathrm{hd}(\psi_r(\rho), \psi_x(q)) = \mathrm{hd}(\rho, q)`$ で（$`\rho = q`$ なら像も等しい）、jump は等しい。
2. $`q`$ が動かず、$`\rho`$ が $`C \in \mathcal{A}_r`$ により動くとき（$`C \le \rho \in S_C`$）. 補題 10.47 の証明の $`Z_C`$ について $`(r, Z_C)`$ があり、$`Z_C \le C \le \rho \le q`$ である。$`Z_C \lt q`$ なら、補題 10.47 の証明の 2 と同じく（$`M(t)`$ で $`P(q) = \rho`$ と `P_rowShadow`、$`(x, Z_C)`$ のすぐ上の節点とその父は $`M(a)`$ と $`M(t)`$ で同じ）$`C \in \mathcal{A}_x`$ である。$`q \in S_C`$ なら $`q`$ は $`C`$ で動くので、$`q \notin S_C`$ で、$`\rho, \psi_r(\rho) \in S_C`$ と (H3) から $`\mathrm{hd}(\psi_r(\rho), q) = \mathrm{hd}(\rho, q)`$ である（どちらの組も等しくない）。$`Z_C = q`$ なら $`\rho = q = C`$ で、$`\psi_r(\rho) = \kappa^{(1)}_C \gt C = \psi_x(q)`$（補題 10.19 (ii)）となり、$`\rho_{t'} \le q_{t'}`$ に反する。
3. どちらも動かないとき. 明らかである。∎

よって (F) は 1 つ目と 2 つ目、つまり 12-leaves §7 の「(A) の枠」の対応を行で書いたものに帰着する。これは 13-tie の (TIE) に帰着してある（12-leaves §7.2）。12-leaves §7 の表で「$`\rho`$ だけ $`\varphi`$」となった組は、$`r = c_r`$ で $`\rho_t \ge \tau(z)`$ のもので、そこでは $`\psi_r(\rho_t) = \rho_t`$ が列 $`x_0`$ の同じ行の節点 $`\varphi(\rho_t)`$ である（`kk-tpa1.cjs` の $`\psi`$ は、列 $`c_r`$ では行 $`\tau(z)`$ 以上を別に扱う）。

**補題 10.54**（(Σ4) の帰着）. 補題 10.51 の仮定と (FT2′) のもとで、(Σ4) は次の (FT2″) と同じである。

> (FT2″) $`M(\Psi^z(b))`$ の列 $`X + w`$ で $`t'`$ の枠で上がる行のうち、$`\psi(D)`$（$`D \in \mathrm{Asc}^t_{\mathrm{off}}(X)`$）の形でないものは、どれもある $`C \in \mathrm{Asc}^z_{\mathrm{off}}(X)`$ の開区間 $`(C, \kappa^{(1)}_C)`$ に入る。

(FT2′) の後半は、この行が写し (b) の行、つまり $`(C, \kappa^{(1)}_C]`$ に入ることなので、(FT2″) は (FT2′) の後半から $`\kappa^{(1)}_C`$ を除いたものである。

証明. 上がる行は根の行である。$`(C, \kappa^{(1)}_C]`$ は $`S_C`$ の中で $`C`$ より上にあるので、補題 10.41 (ii) から、上がる $`z`$ の根の行ごとに交わらない。

(Σ4) から (FT2″)：(Σ4) の $`E`$ と $`C`$ について、$`E \lt \beta^+_E \le \kappa^{(1)}_C`$ である。(FT2′) から $`E`$ は写し (b) の行なので $`E \ne C`$ で、$`E \in (C, \kappa^{(1)}_C)`$ である。

(FT2″) から (Σ4)：$`E \in (C, \kappa^{(1)}_C)`$ とする。$`E`$ は $`\psi_r`$ の像でない。$`\psi_r(D) \in (C, \kappa^{(1)}_C)`$ とすると、$`D`$ が動かなければ $`D`$ は $`S_C`$ の中で $`C`$ より上にあって $`C`$ で動くはずで、$`C'' \in \mathcal{A}_r`$ で動けば $`\psi_r(D)`$ は $`S_{C''}`$ の中で $`C''`$ 以上にあり、補題 10.41 (ii) から $`C'' = C`$ となって $`\psi_r(D) \ge \kappa^{(1)}_C`$ である。よって補題 10.51 の後半から、$`E \in (C', \kappa^{(1)}_{C'})`$ となる $`C' \in \mathcal{A}_r`$ があり、区間は交わらないので $`C' = C`$ である。補題 10.51 の証明の (b) から $`\kappa^{(1)}_C \in \mathcal{R}_{t'}`$ である。$`E \ne \rho_{t'} = \psi_r(\rho_t)`$ なので、補題 10.49 から $`N_{t'}(E) = \mathrm{hd}(E, E^+)`$ で、$`E \lt E^+ \le \kappa^{(1)}_C`$ と (H1) から $`\mathrm{hd}(E, \kappa^{(1)}_C) \ge N_{t'}(E)`$ である。(H3) から $`\kappa^{(1)}_C \notin B_{N_{t'}(E)}(E) = S_E`$ なので、$`\beta^+_E \le \kappa^{(1)}_C`$ である。∎

(Σ4) の数値（15-band §1 の表）は、補題 10.54 から (FT2″) の数値でもある。

数値（[tools/kk-frame.cjs](../tools/kk-frame.cjs)、[tools/kk-level.cjs](../tools/kk-level.cjs)、[tools/kk-other.cjs](../tools/kk-other.cjs)、公式の規則、$`a = z[1], z[2]`$）：

| 標本 | (F) | 補題 10.48 の式 | $`N_{t'}(\psi(D)) = N_t(D)`$ | ほかの根の行がすき間 | (B₁) |
|---|---|---|---|---|---|
| d5（6 に 1 つ） | 5586 | 37126 | 14265 | 656 | 346 |
| d6-1（16 に 1 つ） | 3846 | 34034 | 11312 | 1635 | 211 |
| 公式の幅優先 3000 個（3 つに 1 つ） | 10067 | 202581 | 78251 | 0 | 972 |

外れは 0 である。(F) は (A) の組ごと、補題 10.48 の式は枠 $`z`$、$`t`$、$`t'`$ の根の列の $`\tau`$ より下の行ごと、$`N`$ の一致は $`\mathcal{R}_t`$ の $`\tau(t)`$ より下の行ごと、ほかの根の行は $`t'`$ の根の行ごと、(B₁) は $`z`$ ごとに数えた。(F) は $`r = c_r`$ でも $`r \gt c_r`$ でも成り立った。「ほかの根の行がすき間」のうち $`r = c_r`$ の組は、d5 で 209、d6-1 で 359 である。$`M(u)`$ の列 $`x_0`$ が $`\mathcal{K}_z`$ と列 $`c_r`$ の $`\tau(z)`$ 以上の行の和であることも、(A) の組ごとに確かめた（[tools/kk-col0.cjs](../tools/kk-col0.cjs)）。


## (Σ1b) の帰着

以前の (Σ1b)（$`M(a)`$ の列 $`x`$ の $`\mathrm{row}(q_t)`$ 以下のすべての行 $`\gamma`$ について $`C \in \mathrm{Asc}^z_{\mathrm{off}}(r)`$）が使われていたのは、補題 10.47 の $`\gamma = D`$（$`t`$ の根の行、証明の 1）と $`\gamma = \kappa^t_D`$（証明の 4）と、補題 10.52、10.53 の (a′) の $`\gamma = C' \in \mathcal{A}_x`$ だけである。(Σ1b) はどの形でも偽なので（下の数値）、使わない形に替えた。1 つ目は (Σ1) を弱めて (PR) と (a)、(c) から示し（15-band の補題 10.47）、2 つ目は (b)、3 つ目は (c) で示す。

**補題 10.55**（境界の列からの行の中の鎖）. 枠 $`f`$ と $`f`$ の根の行 $`D`$ について、次が成り立つ。

- (i) 列 $`c`$ が行 $`D`$ の節点を持ち、そこから $`(r_f, D)`$ への $`P`$ の道があるとする（$`r_f`$ は根の列。$`c = x_f`$ はこれを満たす）。列 $`c`$ の行 $`y \in (D, \beta^+_D)`$ について、$`(c, y)`$ からの行 $`y`$ の $`P`$ の鎖は、列 $`r_f`$ 以下の列に着かない。
- (ii) 行 $`Z \le \mathrm{row}(\rho_f)`$ で $`(x_f, Z)`$ があるとする。$`(x_f, Z)`$ からの行 $`Z`$ の $`P`$ の鎖が列 $`r_f`$ 以下の列に着くなら、$`Z`$ は根の列の行で、鎖は $`(r_f, Z)`$ を通る。

証明. (i)：`root_interval_parent` を $`m = (r_f, D)`$、$`\xi = \beta^+_D`$ で使う。$`S_D`$ の水準は 2 以上なので $`\beta^+_D`$ は極限順序数で、$`D + 1 \lt \beta^+_D`$ である。根の列の $`D`$ の次の行 $`D^+`$ は、補題 10.48 から $`\mathrm{hd}(D, D^+) \ge L_D - 1`$ なので $`S_D = B_{L_D - 1}(D)`$ に入らず、$`\beta^+_D`$ 以上である。$`c = x_f`$ が仮定を満たすことは、補題 10.19 (i)（枠 $`f`$）と $`D \le \mathrm{row}(\rho_f)`$ から出る。$`(c, y)`$ は区間に入る。鎖の節点の行はどれも $`y \gt D`$ なので、2 つ目の場合は起きず、鎖の節点はすべて区間に入る。区間に入る節点の列は $`r_f`$ 以上である（$`P`$ は列を減らす）。列 $`r_f`$ の節点なら行は $`(D, \beta^+_D)`$ にあるが、$`D`$ は $`S_D`$ の中の根の列の最も高い行なので、そのような節点は無い。

(ii)：$`D'`$ を根の列の行で $`Z`$ 以下の最大のものとする（行 0 はどの列にもある）。$`D' = Z`$ なら、補題 10.19 (i)（枠 $`f`$）から $`(x_f, Z)`$ から $`(r_f, Z)`$ への行の中の $`P`$ の道があり、$`P`$ は関数なので鎖はそこを通る。$`D' \lt Z`$ なら、$`D' \lt \mathrm{row}(\rho_f)`$ で、根の列の次の行 $`D'^+`$ は $`Z`$ より大きい。補題 10.49 から $`N_f(D') = \mathrm{hd}(D', D'^+) =: k`$ で、組み立てから $`D'^+ = D'_{\ge k} + \omega^k`$ である。$`D' \lt Z \lt D'^+`$ から $`k \ge 1`$ なので、$`D'`$ は $`f`$ の根の行で、$`\beta^+_{D'} = D'^+ \gt Z`$ である。(i) から、鎖は列 $`r_f`$ 以下の列に着かない。∎

**補題 10.56**（根の列と境界の列の鎖）. (A) の場合で $`r \gt c_r`$ とする。

次が成り立つ。

- (a) $`t`$ の根の行 $`D`$ と $`C \le D \in S_C`$ となる $`z`$ の根の行 $`C`$ について、$`(r, Z_C)`$ があれば、$`M(a)`$ で $`(x, Z_C)`$ からの行 $`Z_C`$ の鎖は $`(r, Z_C)`$ を通る。よって $`C \in \mathrm{Asc}^z_{\mathrm{off}}(x)`$ と $`C \in \mathrm{Asc}^z_{\mathrm{off}}(r)`$ は同じである。
- (b) $`t`$ の根の行 $`D`$ と $`C' \le \kappa^t_D \in S_{C'}`$ となる $`z`$ の根の行 $`C'`$ について、$`D \lt C'`$ なら $`C' \notin \mathrm{Asc}^z_{\mathrm{off}}(x)`$（$`M(a)`$ で）である。
- (c) $`z`$ の根の行 $`C' \in \mathrm{Asc}^z_{\mathrm{off}}(x)`$（$`M(a)`$ で）が $`C' \le \mathrm{row}(q_t)`$ なら、$`C' \in \mathrm{Asc}^z_{\mathrm{off}}(r)`$ である。

(a) は補題 10.47 の証明の 2 と補題 10.52 の 1 つ目に、(b) は補題 10.47 の証明の 4 に、(c) は補題 10.52 の (a′) に使う。

証明. (a)：15-band の補題 10.47 の証明の 2 である（そこでは $`(r, Z_C)`$ があることだけを使う）。

(b)：$`Z' = Z_{C'}`$ とする。$`D \lt C'`$ なので $`D \le Z'`$ で（$`C'_0 \ge 1`$ なら $`Z' = C' - 1 \ge D`$）、$`Z' \le C' \le \kappa^t_D \le \mathrm{row}(q_t)`$、$`\kappa^t_D \lt \beta^+_D`$ である。$`C' \in \mathrm{Asc}^z_{\mathrm{off}}(x)`$、つまり $`M(a)`$ で $`(x, Z')`$ からの行 $`Z'`$ の鎖が $`c_r`$ に着くとして、矛盾を導く。

1. $`Z' \lt \mathrm{row}(q_t)`$ のとき. 補題 10.47 の証明の 2 と同じく（$`Z' \lt \mathrm{row}(q_t)`$ なので、$`(x, Z')`$ のすぐ上の節点とその父は $`M(a)`$ と $`M(t)`$ で同じである）、$`M(t)`$ でも鎖は $`c_r \lt r`$ に着く。$`Z' \gt D`$ なら、$`Z' \in (D, \beta^+_D)`$ は列 $`x`$ の行なので、補題 10.55 (i) から鎖は列 $`r`$ 以下の列に着かず、矛盾する。$`Z' = D`$ なら、$`D \le \mathrm{row}(\rho_t)`$ なので補題 10.55 (ii) から鎖は $`(r, D)`$ を通り、$`P(r, D)`$ は行 $`D`$ にある。事実 10.1 から $`(r, D)`$ のすぐ上の節点の行は $`D + 1`$ で、$`S_D`$ の水準は 2 以上なので $`D + 1 \lt \beta^+_D`$ である。これは $`D`$ が $`S_D`$ の中の列 $`r`$ の最も高い行であることに反する。
2. $`Z' = \mathrm{row}(q_t)`$ のとき. $`C'_0 = 0`$、$`C' = \kappa^t_D = \mathrm{row}(q_t)`$ である。下の (c) の証明の 2 と同じく、$`\rho_t`$ の行は $`C'`$ である（そこでは $`C' \in \mathrm{Asc}^z_{\mathrm{off}}(x)`$ と $`C' = \mathrm{row}(q_t)`$ だけを使う）。$`\rho_t`$ は列 $`r`$ の節点で、$`C' \in (D, \beta^+_D)`$ なので、1 と同じく $`D`$ が根の行であることに反する。

(c)：$`Z = Z_{C'}`$ とする。仮定から、$`M(a)`$ で $`(x, Z)`$ からの行 $`Z`$ の鎖は $`c_r`$ に着く。$`Z \le C' \le \mathrm{row}(q_t)`$ である。

1. $`Z \lt \mathrm{row}(q_t)`$ のとき. 補題 10.47 の証明の 2 と同じく、$`M(t)`$ でも鎖は $`c_r \lt r`$ に着く。$`Z \le \mathrm{row}(\rho_t)`$ なら、補題 10.55 (ii) から鎖は $`(r, Z)`$ を通る。$`Z \gt \mathrm{row}(\rho_t)`$ なら $`\rho_t \ne q_t`$ で、補題 10.49 から $`\rho_t`$ は $`t`$ の根の行で $`\beta^+_{\rho_t} = \tau(t)`$ である。$`Z \in (\rho_t, \tau(t))`$ は列 $`x`$ の行なので、補題 10.55 (i) から鎖は列 $`r`$ 以下に着かず、矛盾する。
2. $`Z = \mathrm{row}(q_t)`$ のとき. $`C'_0 \ge 1`$ なら $`Z = C' - 1 \lt \mathrm{row}(q_t)`$ なので、$`C'_0 = 0`$、$`C' = \mathrm{row}(q_t)`$ で、$`M(a)`$ で $`(x, C') = q_t`$ は marker である。$`q_t`$ から父を探す道（13-tie §1）の節点を $`w_1, w_2, \ldots`$ とする。カーソルの次の位置は今の位置だけで決まるので、$`w_k`$ から父を探す道は $`w_{k+1}, w_{k+2}, \ldots`$ である。$`M(a)`$ で $`q_t`$ のすぐ上の節点の父は、$`v(w_k) \lt v(q_t)`$ となる最初の $`w_m`$ で、marker なので行 $`C'`$ にある。道の行は増えず、$`C'`$ 以下から始まるので、$`w_1, \ldots, w_m`$ の行はどれも $`C'`$ である。$`M(t)`$ の列 $`x`$ は $`q_t`$ 以下で同じ行と父を持ち、末項が 1 大きいので、値はどれも 1 大きい。道は同じなので、$`\rho_t`$ は $`v(w_k) \le v(q_t)`$ となる最初の $`w_{m'}`$（$`m' \le m`$）で、行は $`C'`$ である。$`m' = m`$ なら、$`(x, C')`$ からの鎖は $`\rho_t = (r, C')`$ を通る。$`m' \lt m`$ なら $`v(r, C') = v(q_t) \gt 1`$ で、$`(r, C')`$ から父を探す道 $`w_{m'+1}, \ldots`$ で値が $`v(q_t)`$ より小さい最初の節点は $`w_m`$ なので、$`P(r, C') = w_m`$ である。どちらでも $`(r, C')`$ からの行 $`C'`$ の鎖は $`c_r`$ に着く。∎

以前は (b) の代わりに $`C' \le D`$ を示そうとし、そのために次の (K⁺) を仮定していた。

> (K⁺) $`t`$ の根の行 $`D`$ について、列 $`c_r`$ の行で $`\tau(z)`$ より下のものは、$`(D, \beta^+_D)`$（$`t`$ の帯）に入らない。

(K⁺) と、$`C' \le D`$ と、元の形の (Σ1b) は偽である。d6-1 の全部で、$`z = (1,3,9,26,28,34,24)`$、$`x = 5`$、$`r = 4`$ では、列 4 の行は $`0, 1, \omega`$、$`D = 1`$（$`S_D = [0, \omega)`$）、$`\kappa^t_D = 2`$ で、$`z`$ の根の行 $`C' = 2`$（列 $`c_r = 2`$ の行）が $`(D, \beta^+_D)`$ に入る。このとき $`C'`$ は $`\mathrm{Asc}^z_{\mathrm{off}}(X)`$ にも $`\mathrm{Asc}^z_{\mathrm{off}}(x)`$ にも入らず、(b) のとおりである。

数値（[tools/kk-kplus.cjs](../tools/kk-kplus.cjs) の (N)、公式の規則、$`a = z, z[1], z[2]`$）。(b) の場合（$`D \lt C' \le \kappa^t_D \in S_{C'}`$）は、d5 の全部と幅優先 3000 個の全部では起きず、d6-1 の全部で 10 組起き、どれも $`C' \notin \mathrm{Asc}^z_{\mathrm{off}}(x)`$ だった。

以前は補題 10.47 のために、次の (BM) も仮定していた。

> (BM) $`a \in \lbrace z, z[n-1] \rbrace`$ の列 $`c \in (c_r, |a|)`$ と $`z`$ の根の行 $`C`$ について、$`M(a)`$ の列 $`c`$ が $`(C, \beta^+_C)`$ に行を持てば、$`C \in \mathrm{Asc}^z_{\mathrm{off}}(c)`$ である。

(BM) も偽である（[tools/kk-bm.cjs](../tools/kk-bm.cjs)）。抜き取った標本（d5 の 6 に 1 つ、d6-1 の 8 に 1 つ、幅優先の 3 に 1 つ）では外れが無かったが、d6-1 の全部では 36493 組のうち 54 組で外れる。例：$`z = (1,4,16,48,121,279,623,1370,1356,104,177)`$ の列 5 は行 $`0, \ldots, 5, \omega, \omega + 1, \omega 2`$ を持ち、$`z`$ の根の行 $`C = \omega`$ について $`(5, \omega)^+ = \omega + 1 \in S_C`$ だが、$`C \notin \mathrm{Asc}^z_{\mathrm{off}}(5)`$ である。(K⁺) も d6-1 の全部で、$`r \gt c_r`$ の 62401 組のうち 16 組で外れる。

## (T3) の証明

**補題 10.59**（末項を 1 増やした列の境界の行）. 合法な列 $`s`$ の最後の列 $`y`$ の節点を下から $`u_0, \ldots, u_T`$ とし、$`s^+`$ を $`s_y`$ だけ 1 増やした列、$`\tau^+`$ を $`M(s^+)`$ の列 $`y`$ の一番上の節点の行とする。$`M(s^+)`$ の列 $`y`$ の行が $`\tau^+`$ より下の節点は、$`M(s)`$ の列 $`y`$ の行が $`\tau^+`$ より下の節点と、同じ行と同じ父を持つ。

証明. 06-k1 の補題 4.1 の $`k`$ と $`q`$ を取る。補題 4.1 から、$`M(s^+)`$ の列 $`y`$ は、$`u_0, \ldots, u_k`$ と同じ行と父の節点と、その上の行 $`\tau^+ = u_k + \omega^e`$（$`e = \mathrm{jump}(q, u_k)`$）の頂上からなる。$`k = T`$ なら、これで終わる。$`k \lt T`$ とする。$`u_{k+1}`$ の父 $`p = \pi(u_{k+1})`$ は $`u_k`$ からの探し方が止まる節点で、$`q \in \mathrm{Vis}(u_k)`$ はそれより先に訪れる。カーソルが止まる節点の行は増えない（07-psi の (V1)、10-kk の事実 10.1 の証明）ので、$`p \le q \le u_k`$（行）である。$`u_{k+1} = u_k + \omega^{e'}`$、$`e' = \mathrm{jump}(p, u_k)`$ で、$`e' \ge e`$ である。実際、$`q = u_k`$ なら $`e = 0`$ で、そうでなければ (H1) から $`\mathrm{hd}(p, u_k) \ge \mathrm{hd}(q, u_k)`$ である（$`p = q`$ なら等しい）。よって $`u_{k+1} \ge \tau^+`$ で、列の行は上へ増えるので、$`u_{k+1}, \ldots, u_T`$ はどれも $`\tau^+`$ 以上である。∎

(T3) は、$`s = u|_{x+w+1}`$（$`s^+ = t'`$）にこの補題を使い、$`M(u)`$ が $`\Psi^z(a)`$ の組み立てた山であること（$`a`$ の公式の (P4)、命題 10.31）から出る。同じく、$`M(t)`$ の列 $`x`$ の行が $`\tau(t)`$ より下の節点は、$`M(a)`$ の列 $`x`$ の行が $`\tau(t)`$ より下の節点と同じ行と父を持つ。
