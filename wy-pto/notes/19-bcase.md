# (TP″$`_{\mathrm{mk}}`$) の (B) の場合：根の列が動かない枠

調べた日は 2026-12-16 である。[18-mkleaf.md](18-mkleaf.md) の続きで、記号は [17-ud.md](17-ud.md) §5 に従う。$`a = W_k`$、$`u = W_{k+1} = \Psi^a(a)`$、$`a`$ の根の列 $`c_r`$、$`x_0 = |a| - 1`$、$`w = x_0 - c_r`$、$`c_r \lt x \lt x_0`$、$`t = a{\uparrow}x`$、$`t' = u{\uparrow}(x+w)`$、$`m \ge 1`$、$`e = t[m]_{\mathrm{mk}}`$、$`e' = t'[m]_{\mathrm{mk}}`$ である。展開も写しもすべて marker の規則で行う。$`t`$、$`t'`$ の根の列を $`r`$、$`r'`$ とする。17-ud の数値では $`r'`$ はいつも $`r + w`$ か $`r`$ で、前者が (A)（18-mkleaf で扱った）、後者が (B) である。このノートは (B) を扱う。$`\lambda = x - r`$ とする。

**2026-12-17 の追記**（[40-review.md](40-review.md) §2）：$`X = r`$ の (★) は系 10.310、$`r = c_r`$ の $`D = E`$ の (BF1g) と (BF1) の逆向きは補題 10.312、命題 10.81 で $`\tau(t') \ne \tau(t)`$ かつ列 $`X`$ で (BF4w) が起こらない場合は補題 10.313、命題 10.80 の $`a = e`$ の場合は 40-review §2.3 で埋めた。

## 0. 要約

- (B) の枠：$`r \le c_r`$ で、$`\rho_{t'}`$ は $`\rho_t`$ と列 $`r`$ の同じ節点である（(B0)。(TIE) と 13-tie の補題 10.83 から示した）。$`\tau(t') = \tau(t)`$ は、補題 10.84 で、ほとんどの場合を示し、残りを主張 (BT) に帰着し、(BT) は補題 10.96 で示した。$`\tau(t') \ne \tau(t)`$ は $`r = c_r`$ の少数の組だけで、そのとき (BF4w) が起こる。その場合の (BF0) と (BF2) は補題 10.97 で示した。
- 命題 10.80：(TP″$`_{\mathrm{mk}}`$) の (B) を、列ごとの等式 (★)（$`\Psi^a`$ と $`t`$ の写しの合成は $`t'`$ の写し）に帰着した。$`\Psi^a`$ の局所性と単調性、(R$`_{\mathrm{mk}}`$ t′) だけを使う。
- 命題 10.81：(★) を、帯の事実 (BF0)–(BF4′) に帰着した。計算は 14-tp の補題 10.38 と、帯の中の順序数の足し算（§3.3 の (∗)）である。
- 補題 10.84：$`\tau(t') = \tau(t)`$ なら (BF0) が成り立つ。
- **2026-12-17 の追記**：(RR) は要らなくなった。補題 10.88、10.98 で (RR) を使う所は、[39-edge.md](39-edge.md) の補題 10.307（合法な列一般で成り立つ）で置き換わる（系 10.308）。以下は追記の前の記述である。
- 帯の事実のうち残るのは、$`r \lt c_r`$ の (RR) だけである（§5）。(BF1a) は補題 10.98 で (RR) から、(BF1b) は 20-rr の補題 10.99 で無条件に示した。(RR) は 20-rr の補題 10.100 で、探し方の非交差 (NC)（[21-nc.md](21-nc.md)）に帰着し、(NC) は 1 つの場合 (Cr) を除いて示した。(NC) も (RR) も合法な列一般では偽で（21-nc §4、§5）、標準形の $`a`$ でだけ成り立つ（数値）。
- 数値：(★) と帯の事実は、幅優先 3000 個、d5、d6-1、d7-1 の全部の組で成り立った（§4）。

## 1. 枠の形

$`q_0`$ を、$`a`$ と $`e`$ が初めて違う位置とする（$`a`$ が $`e`$ の真の prefix なら $`q_0 = |a|`$）。(TP″$`_{\mathrm{mk}}`$) の前提 $`a \le e`$ のもとでは、$`e`$ は $`a`$ の真の prefix でない（そうなら $`e \lt a`$）。18-mkleaf §0 から $`e|_{\le x} = a|_{\le x}`$ なので、$`q_0 \gt x`$ である。

> (B0) $`r \le c_r`$ で、$`t'`$ の頂上の父 $`\rho_{t'}`$ は $`\rho_t`$ と列 $`r`$ の同じ節点である。

(B0) は、18-mkleaf の (F$`_{\mathrm{mk}}`$) と同じ枠の対応の主張である。06-k1 の補題 4.1 から、$`q_t`$ は $`M(a)`$ の列 $`x`$ で初めて等号が出る節点、$`\rho_t`$ はその等号の節点で、13-tie の (TIE) から、$`(q_{t'}, \rho_{t'})`$ は $`(q_t, \rho_t)`$ の像である。列 $`r \lt c_r`$ の節点の像はその節点そのもので、列 $`c_r`$ の節点の像はその節点か列 $`x_0`$ の節点である。(TIE) は行が $`\tau(a)`$（$`M(a)`$ の列 $`x_0`$ の頂上の行）より小さい節点についての主張で、$`\mathrm{row}(q_t) \ge \tau(a)`$ の組には使えない（13-tie §1 の「(A) の枠」も同じ）。行 $`\tau(a)`$ 以上の節点からの父の探し方は、列 $`c_r`$ より右で行 $`\tau(a)`$ より下の節点を通ることがある（下の表）。そこで 13-tie §8 で、(TIE) を行 $`\tau(a)`$ 以上の節点に広げた（補題 10.82、10.83）。境界で初めて $`\tau(a)`$ より下に入る記録は、列 $`c_r`$ では $`\rho^*`$、列 $`c_r`$ より右では持ち上がる marker でない節点で、その像から先は (TIE) の (R) の記録の列になる。よって (B0) は示された。

| 標本 | (A) で $`\mathrm{row}(q_t) \ge \tau(a)`$ | (A) で $`\lt`$ | (B) で $`\ge`$ | (B) で $`\lt`$ | 列 $`(c_r, x_0)`$ の行 $`\tau(a)`$ 以上の頂上でない節点からの探し方：通らない / 通る |
|---|---:|---:|---:|---:|---:|
| d5 | 7778 | 3948 | 322 | 108 | 10597 / 0 |
| d6-1 | 14766 | 8120 | 561 | 166 | 30647 / 30 |

（$`k \le 1`$ の枠 $`a = W_k`$。d6-1 の「通る」の例：$`a = (1,5,23,96,368,1307,4352,13739,41505,8)`$、$`x = 8`$、節点の行 $`\omega^2 = \tau(a)`$、通る節点は列 7 の行 $`\omega + 4`$。）

$`q_0 - x`$ はほとんどの組で 1 だった。12-leaves §7 は (B) で $`q_0 - x \lt \lambda`$（$`q_0`$ は $`e`$ の最初の区画の中）と書いたが、d6-1 では $`q_0 - x = \lambda`$ の組が 3 つあった（例：$`z = (1,3,6,12,9)`$、$`x = 2`$、$`r = 0`$、$`m = 2`$。$`e = (1,3,6,12,24,48)`$ の最初の区画 $`(6, 12)`$ は $`a`$ の位置 2、3 と同じで、$`q_0 = 4`$ は 2 つ目の区画の最初である）。以下の帰着は $`q_0`$ の位置によらない。

## 2. (★) への帰着

$`r \le X`$ の列 $`X`$ について、次の 3 つの列を置く。

- $`V_X`$：$`M(e)`$ の列 $`X + \lambda`$。
- $`V^a_X`$：$`\Psi^a`$ が $`e`$ から組み立てる山 $`B_e`$ の列 $`X + \lambda + w`$。
- $`V'_X`$：$`R_{\mathrm{mk}}(t', m)`$ の列 $`X + \lambda + w`$。

> (★) $`r \le X \le \min(q_0, x_0) - \lambda`$ の列 $`X`$ で、$`V^a_X`$ と $`V'_X`$ はどちらも組み立てられ、同じ行に同じ父の列の節点を持つ。

$`X + \lambda + w \lt x + w + (x + w - r)`$ なので（$`X \le x_0 - \lambda`$ と $`x \gt c_r \ge r`$ から）、$`V'_X`$ は $`t'`$ の展開の最初の区画（$`u`$ の列 $`r, \ldots, x + w - 1`$ の写し）の中にある。

**命題 10.80**（(B) の帰着）. (B) の場合で、(R$`_{\mathrm{mk}}`$ t′)（17-ud）と (★) が成り立つとする。このとき (TP″$`_{\mathrm{mk}}`$) が成り立つ。

証明. $`u`$ が $`e'`$ の prefix でないとし、(TP″$`_{\mathrm{mk}}`$) の $`q`$、$`q'`$ を取る。

1. 左辺の $`q_0 + w`$ より左. $`e|_{\lt q_0} = a|_{\lt q_0}`$ なので、局所性から、$`B_e`$ の列 $`0, \ldots, q_0 + w - 1`$ は、$`\Psi^a`$ が $`a`$ から組み立てる山の同じ列で、それは補題 10.65 から $`M(u)`$ の列である。
2. 右辺の $`x + w`$ より左. (R$`_{\mathrm{mk}}`$ t′) から $`R_{\mathrm{mk}}(t', m) = M(e')`$ で、$`e'|_{\lt x + w} = t'|_{\lt x + w} = u|_{\lt x + w}`$ なので、列 $`0, \ldots, x + w - 1`$ は $`M(u)`$ の列である。
3. 右辺の $`x + w`$ から $`q_0 + w - 1`$ まで. $`0 \le j \lt q_0 - x`$ について、$`X = r + j`$ は $`X \le \min(q_0, x_0) - \lambda`$ を満たす（$`q_0 \le x_0`$ なら $`X \lt q_0 - \lambda`$、$`q_0 = x_0 + 1`$ なら $`X \le x_0 - \lambda`$）。(★) から、$`R_{\mathrm{mk}}(t', m)`$ の列 $`x + w + j`$ は $`B_e`$ の同じ列で、1 から $`M(u)`$ の列である。2 とあわせて、$`R_{\mathrm{mk}}(t', m)`$ の列 $`0, \ldots, q_0 + w - 1`$ は $`M(u)`$ の列で、とくに $`e'|_{\lt q_0 + w} = u|_{\lt q_0 + w}`$ である。
4. $`a`$ が $`e`$ の真の prefix のとき. $`q_0 + w = |u|`$ なので、3 から $`u`$ は $`e'`$ の prefix で、前提に反する。よってこの場合は起こらない。
5. $`q_0 \lt |a|`$ のとき. $`a_{q_0} \lt e_{q_0}`$ である。命題 10.68 の証明で使った単調性（10-kk の命題 10.17 と 07-psi の補題 5.6）から、$`\Psi^a(e)_{q_0 + w} \gt u_{q_0 + w}`$ である。$`X = q_0 - \lambda`$ の (★) から、$`R_{\mathrm{mk}}(t', m)`$ は列 $`q_0 + w`$ を持ち、それは $`B_e`$ の列 $`q_0 + w`$ と同じなので、$`e'_{q_0 + w} = \Psi^a(e)_{q_0 + w} \ne u_{q_0 + w}`$ である。3 とあわせて $`q = q_0 + w \le |e'| - 1`$、$`q' = q`$ で、$`B_e`$ は列 $`0, \ldots, q'`$ で $`R_{\mathrm{mk}}(t', m)`$ と一致する。∎

12-leaves §7 の「(B) では $`q = q_0 + w`$」は、この証明の 5 である。

## 3. 帯の計算

### 3.1 3 つの写し

$`X`$ を (★) の範囲の列とし、$`b = t[m-1]_{\mathrm{mk}}`$、$`b' = t'[m-1]_{\mathrm{mk}}`$ とする。

- $`t[0]_{\mathrm{mk}} = a|_{\lt x}`$ は $`t[1]_{\mathrm{mk}}`$ の prefix で、局所性から $`n`$ についての帰納法で $`t[n-1]_{\mathrm{mk}}`$ は $`t[n]_{\mathrm{mk}}`$ の prefix である。よって $`b`$ は $`e`$ の prefix で、$`X \lt q_0`$ から $`M(b)|_{\le X} = M(a)|_{\le X}`$ である。$`V_X`$ は、枠 $`t`$ で $`M(b)`$ の列 $`X`$ を区画 1 に写した列である。
- 同じく $`b'|_{\le X} = u|_{\le X}`$ で、$`X \lt x_0`$ から $`M(u)|_{\le X} = M(a)|_{\le X}`$ である。$`V'_X`$ は、枠 $`t'`$ で $`M(a)`$ の列 $`X`$ を区画 1 に写した列である。
- $`V^a_X`$ は、枠 $`a`$ で $`M(e)`$ の列 $`X + \lambda`$（すなわち $`V_X`$）を写した列である。$`M(e)|_{\lt X + \lambda} = M(a)|_{\lt X + \lambda}`$ である（$`X + \lambda \le q_0`$）。

3 つとも 11-ss の補題 10.20（区画 1、marker の規則）の形である。記号を置く。

- $`\mathcal{R}`$：$`M(a)`$ の列 $`r`$ の行。$`t`$ と $`t'`$ の根の列はどちらもこの列である。
- $`\mathcal{K}_t`$：$`M(a)`$ の列 $`x`$ の行のうち $`\tau(t)`$ より下のもの（枠 $`t`$ の境界の列）。$`\mathcal{K}_{t'}`$：$`M(u)`$ の列 $`x + w`$ の行のうち $`\tau(t')`$ より下のもの。$`\mathcal{B}_1`$：枠 $`a`$ の境界の列の行（18-mkleaf と同じ）。
- 枠 $`t`$ の根の行 $`E`$ の帯を $`S_E`$、枠 $`a`$ の根の行 $`D`$ の帯を $`S^a_D`$ とし、帯 $`S`$ の上端を $`\mathrm{end}(S)`$ と書く。$`\kappa^t_E = \max(\mathcal{K}_t \cap S_E)`$、$`\kappa^a_D = \kappa^{(1)}_D`$（枠 $`a`$）とする。
- $`\mathrm{Asc}^t(X)`$：$`M(a)`$ で行の $`P`$ の鎖が列 $`X`$ から列 $`r`$ に着く根の行（marker の規則で上がる根の行）。$`p_E = g^t(X, E)`$ をその鎖の段の数とする。鎖は $`M(a)|_{\le X}`$ の中にあるので、$`t'`$ でも同じ鎖である。

補題 10.20 から、枠 $`f \in \lbrace t, t' \rbrace`$ の写しは次のとおりである（$`\kappa^f_E`$ は $`\mathcal{K}_f`$ の帯の中の最大）。$`E \in \mathrm{Asc}^f(X)`$ について、(a) 列 $`X`$ の行 $`y \in S^f_E`$、$`y \gt E`$ は $`\kappa^f_E + (-E + y)`$ に移り、(b) $`(E, \kappa^f_E]`$ の行のうち $`\mathrm{ex}_{\mathcal{K}_f}`$ が $`p_E`$ 以下のもの、すなわち $`\mathcal{F}_{\mathcal{K}_f}(p_E) \cap (E, \kappa^f_E]`$ に写しの節点がある。ほかの行は動かない。(a) の節点の父の列は $`\varphi^f(\mathrm{col}\,\pi(y))`$、(b) の節点の父の列は $`\varphi^f(\mathrm{col}\,P(X, E))`$ で、列 $`c \ge r`$ について $`\varphi^t(c) = c + \lambda`$、$`\varphi^{t'}(c) = c + \lambda + w`$、$`c \lt r`$ では $`\varphi^f(c) = c`$ である。補題 10.19 (i) から $`\mathcal{K}_f`$ は $`\mathcal{R}`$ の $`\tau(f)`$ より下の行をすべて含む。

### 3.2 帯の事実

> (BF0) $`\mathrm{Asc}^t(X) = \mathrm{Asc}^{t'}(X)`$ で、$`E \in \mathrm{Asc}^t(X)`$ の $`t'`$ の帯は $`S_E`$ である。ただし (BF4w) の $`E`$ では、$`t'`$ の帯は $`S^a_E`$ である。
>
> (BF1) $`V_X`$ の $`\Psi^a`$ で上がる根の行は、ある $`E \in \mathrm{Asc}^t(X)`$ について $`E \lt D \le \kappa^t_E`$（$`r = c_r`$ なら $`E \le D \le \kappa^t_E`$）を満たし、$`M(a)`$ の列 $`x`$ で $`\Psi^a`$ で上がる根の行 $`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ である。$`E \ne D`$ なら $`D`$ は $`V_X`$ の (b) の節点の行である。逆に、この範囲の $`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ は、どれも $`V_X`$ で上がる。この $`D`$ の集まりを $`\mathcal{D}_E`$ と書く。
>
> (BF1g) $`D \in \mathcal{D}_E`$ について、$`M(e)`$ で行 $`D`$ の鎖が列 $`X + \lambda`$ から $`c_r`$ に着く段の数は $`p_E + g^a(x, D)`$ である。
>
> (BF2) $`E \in \mathrm{Asc}^t(X)`$ について、$`\kappa^{t'}_E`$（$`t'`$ の帯の中の $`\mathcal{K}_{t'}`$ の最大）は、$`M(a)`$ の列 $`x`$ の行 $`\kappa^t_E`$ の節点の、$`\Psi^a`$ の像の行である。
>
> (BF4) $`D \in \mathcal{D}_E`$ なら $`S^a_D \subseteq S_E`$ である。ただし次の (BF4w) の場合を除く。(BF4w) $`r = c_r`$、$`D = E`$ で、$`S_E \subsetneq S^a_E`$ である。
>
> (BF4′) $`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ の区間 $`(D, \mathrm{end}(S^a_D))`$ が、ある $`E \in \mathrm{Asc}^t(X)`$ の $`(E, \mathrm{end}(S_E))`$ と交われば、$`D \in \mathcal{D}_E`$ である。

(BF1g) の鎖は、$`E`$ の鎖（列 $`X`$ から $`r`$ まで $`p_E`$ 段）の写しを列 $`x`$（$`r`$ の写し）までたどり、そこから $`M(a)`$ の鎖を $`g^a(x, D)`$ 段たどる、という形である。$`(X + \lambda, D)`$ のすぐ上の節点は (b) の節点か $`(X, E)^+`$ の像で、どちらも父の列は $`\varphi^t(\mathrm{col}\,P(X, E))`$ である。

**補題 10.84**（$`\tau`$ と (BF0)）. (B) の場合とする。

- (i) $`\tau(t') = \tau(t)`$ なら、$`\mathrm{Asc}^t(X) = \mathrm{Asc}^{t'}(X)`$ で、どの $`E`$ でも $`t'`$ の帯は $`S_E`$ である。
- (ii) $`q_t`$ の行が枠 $`a`$ の列 $`x`$ の写しで動かないとき、または、$`\mathrm{row}(q_t) \in (D, \mathrm{end}(S^a_D))`$（$`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$）で $`\mathrm{row}(\rho_t) \notin S^a_D`$ のとき、$`\tau(t') = \tau(t)`$ である。
- (iii) $`\mathrm{row}(q_t) \in (D, \mathrm{end}(S^a_D))`$ で $`\mathrm{row}(\rho_t) \in S^a_D`$、$`\mathrm{row}(\rho_t) \le D`$ のとき、$`\tau(t') = \tau(t)`$ と $`\kappa^a_D \lt \tau(t)`$ は同じである。とくに $`\tau(t) = \mathrm{end}(S^a_D)`$ なら $`\tau(t') = \tau(t)`$ である。

証明. (i) 根の行、その帯、上がるかどうか（marker の規則の (M1) を含む）は、根の列 $`r`$ の行、$`\tau`$、列 $`X`$ からの $`P`$ の鎖で決まる。(B0) から 2 つの枠の根の列は同じ $`r`$ で、鎖は $`M(a)|_{\le X}`$（3.1 から、2 つの枠で同じ）の中にある。

(ii) 06-k1 の補題 4.1 から $`\tau(t) = \mathrm{row}(q_t) + \omega^{j}`$、$`j = \mathrm{jump}(\mathrm{row}(\rho_t), \mathrm{row}(q_t))`$ である（足すとき $`\omega^j`$ より下の項は消える）。(B0) から $`\rho_{t'} = \rho_t`$ で、(F$`_q`$)（13-tie §8）から $`\mathrm{row}(q_{t'})`$ は $`\mathrm{row}(q_t)`$ の写しでの行である。動かなければ $`\tau(t') = \tau(t)`$ である。動くとき、$`S^a_D = [\beta, \beta + \omega^{L-1})`$ とし、$`y = \mathrm{row}(q_t)`$、$`y' = \kappa^a_D + (-D + y)`$ とする。$`y, y' \in S^a_D`$ で、どちらも $`\omega^{L-1}`$ 以上の項が $`\beta`$ と同じである。$`\mathrm{row}(\rho_t) \notin S^a_D`$ なので、$`\mathrm{row}(\rho_t)`$ と $`\beta`$ は $`\omega^{L-1}`$ 以上のある項で違い、その最も高い項は $`y`$ とも $`y'`$ とも同じ所で違う。よって $`\mathrm{jump}(\mathrm{row}(\rho_t), y) = \mathrm{jump}(\mathrm{row}(\rho_t), y') = j \ge L`$ で、$`y`$ と $`y'`$ は $`\omega^j`$ 以上の項が同じなので、$`y + \omega^j = y' + \omega^j`$ である。

(iii) $`\rho = \mathrm{row}(\rho_t)`$、$`y`$、$`y'`$ を (ii) と同じとし、$`B = [b, \tau(t))`$ を $`\rho`$ と $`y`$ を含む最も小さい帯とする（水準 $`j + 1`$）。$`\rho \le D \lt y`$ なので $`D \in B`$ で、$`B \subseteq S^a_D`$ である。$`\kappa^a_D \ge D`$ なので $`y' \ge D + (-D + y) = y`$ である。$`\kappa^a_D \lt \tau(t)`$ なら、$`\kappa^a_D \in B`$ で、$`-D + y \lt \omega^j`$ から $`y' \in B`$ である。$`y'`$ は $`y`$ 以上なので、$`\rho`$ を含む水準 $`j`$ の帯の外にあり、$`\mathrm{jump}(\rho, y') = j`$、$`\tau(t') = y' + \omega^j = \tau(t)`$ である。$`\kappa^a_D \ge \tau(t)`$ なら $`y' \ge \kappa^a_D \ge \tau(t)`$ で、$`\tau(t') \gt y' \ge \tau(t)`$ である。∎

残るのは、$`q_t`$ が動き、$`\mathrm{row}(\rho_t) \in S^a_D`$ の場合 (2b) である。数値（`kk-bcase` と同じ組）：

| 標本 | $`q_t`$ が動かない | 動き、$`\rho_t \notin S^a_D`$ | 2b：$`r \lt c_r`$、$`\mathrm{row}(\rho_t) \lt D`$ | 2b：$`r = c_r`$、$`\rho_t = (c_r, D)`$ |
|---|---:|---:|---:|---:|
| d5 | 364 | 0 | 62 | 4 |
| d6-1 | 650 | 10 | 56 | 11（$`\tau(t') \ne \tau(t)`$ は 1） |

2b では、どの組でも $`\mathrm{row}(\rho_t) \le D`$ で、$`\tau(t') \ne \tau(t)`$ の 1 個を除いて $`\tau(t) = \mathrm{end}(S^a_D)`$ だった。よって (iii) から $`\tau(t') = \tau(t)`$ である。$`\tau(t') \ne \tau(t)`$ の組では $`\kappa^a_D \ge \tau(t)`$ で、(BF4w) が起こる。残る主張は次である。

> (BT) 2b の場合、(BF4w) の場合を除いて $`\tau(t) = \mathrm{end}(S^a_D)`$ である。

2b で $`\mathrm{row}(\rho_t) \le D`$ であることは示せる。13-tie §4 の (QFloor) から、$`q_t`$ からの探し方は、列 $`c_r`$ に着くまで $`S^a_D`$ の中で $`D`$ より上の節点だけを通り、列 $`c_r`$ で最初に訪れる節点は $`(c_r, D)`$ である。(B) では $`\rho_t`$ は列 $`r \le c_r`$ にあるので、$`(c_r, D)`$ か、それより後に訪れる節点である。訪れる節点の行は増えないので、$`\mathrm{row}(\rho_t) \le D`$ である。$`\tau(t) = \mathrm{end}(S^a_D)`$ は、$`\mathrm{row}(\rho_t)`$ と $`\mathrm{row}(q_t)`$ の $`\omega^{L-2}`$ の係数（$`S^a_D`$ の水準を $`L`$ として）が違うことと同じである。$`r \lt c_r`$ の 2b（d5 62 組、d6-1 56 組）では、どの組でも $`\tau(t) = \mathrm{end}(S^a_D)`$ だった。$`\rho_t`$ が行 0 にあるのは d5 58 組、d6-1 42 組である。d5 のどの組と d6-1 の 52 組では $`S^a_D = [0, \omega^{L-1})`$ で、$`D`$ と $`\mathrm{row}(q_t)`$ の次数はどちらも $`L - 2`$ だった。残る d6-1 の 4 組は、$`\tau(a)`$ で切られた底が 0 でない帯だった。

**補題 10.96**（(BT)）. 2b の場合とする。つまり $`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$、$`y = \mathrm{row}(q_t) \in (D, \mathrm{end}(S^a_D))`$、$`\rho = \mathrm{row}(\rho_t) \in S^a_D`$ である。$`\rho`$ と $`y`$ を含む最も小さい帯を $`B`$ とすると、$`\tau(t) = \mathrm{end}(B)`$ で、$`B \subseteq S^a_D`$ である。

- (i) $`r \lt c_r`$ なら、$`(c_r, D)`$ のすぐ上の節点の行は $`\tau(t)`$ で、$`\tau(t) = \mathrm{end}(S^a_D)`$ である。
- (ii) $`r = c_r`$ なら、$`t`$ の帯 $`S_D`$ は $`B`$ である。よって $`\tau(t) = \mathrm{end}(S^a_D)`$ か、$`S_D \subsetneq S^a_D`$（(BF4w) の形）である。

よって (BT) が成り立つ。

証明. $`M(t)`$ の列 $`x`$ の頂上の節点は、父が $`\rho_t`$、すぐ下が $`q_t`$ なので、10-kk の事実 10.1 からその行は $`\tau(t) = \mathrm{end}(B)`$ である（事実 10.1 の行は、2 つの行を含む最も小さい帯の上端である）。$`\rho, y \in S^a_D`$ で、帯は入れ子か交わらないので、$`B \subseteq S^a_D`$ である。

(i) (QFloor) から、$`q_t`$ からの探し方 $`T`$ が列 $`c_r`$ で最初に訪れる節点は $`n = (c_r, D)`$ である。$`r \lt c_r`$ なので、$`\rho_t`$ は $`n`$ より後に訪れる。06-k1 の補題 4.1 から、$`\rho_t`$ より前に訪れる節点の値は $`v(q_t)`$ より大きいので、$`v(n) \gt v(q_t) = v(\rho_t)`$ である。探し方の 1 歩はいまいる節点だけで決まるので、$`n`$ からの探し方は $`T`$ の $`n`$ より後の部分である。よって $`P(n)`$ があり、$`T`$ の上で $`n`$ より後、$`\rho_t`$ 以前にある。つまり $`n^+`$ があって $`\pi(n^+) = P(n)`$ で、訪れる節点の行は増えないので $`\rho \le \mathrm{row}(P(n)) \le D \lt y`$ である。事実 10.1 から $`\mathrm{row}(n^+)`$ は $`\mathrm{row}(P(n))`$ と $`D`$ を含む最も小さい帯の上端で、その帯は $`B`$ に含まれるので $`\mathrm{row}(n^+) \le \mathrm{end}(B) = \tau(t)`$ である。一方、$`n^+`$ は列 $`c_r`$ の $`D`$ より上の節点で、$`D`$ は $`S^a_D`$ の中の列 $`c_r`$ の最も高い行なので（$`S^a_D \subseteq [0, \tau(a))`$）、$`\mathrm{row}(n^+) \ge \mathrm{end}(S^a_D)`$ である。まとめて

```math
\mathrm{end}(S^a_D) \le \mathrm{row}(n^+) \le \tau(t) = \mathrm{end}(B) \le \mathrm{end}(S^a_D)
```

で、すべて等しい。

(ii) 上の段落から $`\rho \le D \lt y`$ なので $`D \in B`$ である。$`\tau(t) = \mathrm{end}(B) \le \mathrm{end}(S^a_D) \le \tau(a)`$ で、$`r = c_r`$ なので、$`t`$ の根の行は $`a`$ の根の行のうち $`\tau(t)`$ より下のものである。$`B \subseteq S^a_D`$ なので、$`B`$ の中の根の行はどれも $`D`$ 以下である。$`\tau(t) = \mathrm{end}(B)`$ なので、$`B`$ は $`[0, \tau(t))`$ を $`\tau(t)`$ のカントール標準形の項で区切った最後の区間で、$`\tau(t)`$ で切る範囲の中で $`D`$ を含む最も大きい帯である。それが $`D`$ より上の根の行を含まないので、$`S_D = B`$ である。$`B \subseteq S^a_D`$ なので、$`S_D = S^a_D`$（このとき $`\tau(t) = \mathrm{end}(S^a_D)`$）か、$`S_D \subsetneq S^a_D`$ である。∎

数値では、$`r \lt c_r`$ で $`T`$ が列 $`c_r`$ を通るとき、$`T`$ が列 $`c_r`$ で最初に訪れる節点のすぐ上の節点の行は、2b に限らず、$`\tau(t) \le \tau(a)`$ ならどの組でも $`\tau(t)`$ だった（d5 71 組）。$`\tau(t) \gt \tau(a)`$ では、それより低いことがある（d5 で 15 組）。

**補題 10.97**（(BF4w) の場合の (BF0) と (BF2)）. (BF4w) の場合とする。つまり $`r = c_r`$、$`E \in \mathrm{Asc}^t(X) \cap \mathrm{Asc}^a_{\mathrm{mk}}(x)`$、$`S_E \subsetneq S^a_E`$ である。$`y = \mathrm{row}(q_t)`$ とし、$`S^a_E`$ の水準を $`L`$ とする。

- (i) $`\rho_t = (c_r, E)`$、$`E \lt y \lt \tau(t)`$ で、$`S_E`$ は $`E`$ と $`y`$ を含む最も小さい帯であり、$`\kappa^t_E = y`$ である。$`M(a)`$ の列 $`x`$ には、行が $`(y, \mathrm{end}(S^a_E))`$ の節点が無い。
- (ii) $`\tau(t') = \mathrm{end}(S^a_E)`$ である。$`t'`$ の根の行は $`t`$ の根の行と同じで、$`E`$ の $`t'`$ の帯は $`S^a_E`$、ほかの根の行の $`t'`$ の帯は $`t`$ の帯と同じであり、$`\mathrm{Asc}^{t'}(X) = \mathrm{Asc}^t(X)`$ である。よって (BF0) が成り立つ。
- (iii) $`\kappa^{t'}_E = \kappa^a_E + (-E + \kappa^t_E)`$ で、これは $`q_t = (x, \kappa^t_E)`$ の $`\Psi^a`$ の像の行である。よって (BF2) が成り立つ。

証明. 帯は wy-wo-por の 03 §1.3 の $`B_d(\beta) = \lbrace \gamma : \gamma_k = \beta_k \ (k \ge d - 1) \rbrace`$ で、$`\tau`$ での区切り $`L_{k,j}`$（03 §2.3）もこの形である。根の帯は、区切りの 1 つに含まれる帯のうち、その中の列 $`c_r`$ の最も高い行が根の行であるものの最大である。

(i) $`S_E`$ の 1 つ上の水準の帯を $`B^{\uparrow}`$ とすると、$`B^{\uparrow} \subseteq S^a_E`$ なので $`B^{\uparrow}`$ の中の列 $`c_r`$ の最も高い行も $`E`$ である。それでも $`S_E`$ が $`B^{\uparrow}`$ まで広がらないので、$`S_E`$ は $`\tau(t)`$ の区切り $`L_{k,j}`$（$`j \lt \tau(t)_k`$）そのもので、$`B^{\uparrow} = B_{k+2}(\tau(t))`$ は $`\tau(t)`$ を含む。よって $`E \lt \tau(t) \in S^a_E`$ で、列 $`c_r = r`$ には行が $`(E, \tau(t)]`$ の節点が無い。$`t`$ は合法な列なので (HB) から $`\rho_t`$ は列 $`r`$ の行が $`\tau(t)`$ より小さい最も高い節点で、$`\rho_t = (c_r, E)`$ である。$`y = E`$ なら事実 10.1 から $`\tau(t) = E + 1`$ で、$`E`$ を含む区切りは水準 1 になり、$`S_E`$ が無いことになる。よって $`y \gt E`$ である。$`y \in (E, \tau(t)) \subseteq S^a_E`$ なので、これは補題 10.96 の 2b の場合（$`D = E`$）で、(ii) から $`S_E`$ は $`E`$ と $`y`$ を含む最も小さい帯 $`B`$ である。18-mkleaf の補題 10.94 から、$`M(a)`$ で $`q_t^+`$ の行は $`\rho_t^+`$ の行に等しい（無ければどちらも無い）。$`\rho_t^+`$ は列 $`c_r`$ の $`E`$ より上の節点なので、行は $`\mathrm{end}(S^a_E)`$ 以上である。よって列 $`x`$ には行が $`(y, \mathrm{end}(S^a_E))`$ の節点が無く、$`\kappa^t_E = \max(\mathcal{K}_t \cap B) = y`$ である。

(ii) (B0) から $`\rho_{t'} = \rho_t = (c_r, E)`$ で、(F$`_q`$)（13-tie §8）と補題 10.20 (a)（枠 $`a`$）から $`\mathrm{row}(q_{t'}) = y' = \kappa^a_E + (-E + y)`$ である。事実 10.1 から、$`\tau(t')`$ は $`E`$ と $`y'`$ を含む最も小さい帯の上端である。$`B \subsetneq S^a_E`$ なので、$`B`$ は $`S^a_E`$ の 1 つの段（$`E`$ の段 $`h_\rho`$）に含まれ、$`-E + y \lt \omega^{L-2}`$ である。補題 10.19 (ii)（枠 $`a`$）から $`\kappa^a_E`$ の段 $`h_\kappa`$ は $`h_\rho + 1`$ 以上で、$`y'`$ は $`\kappa^a_E`$ と同じ段にある。$`E`$ と $`y'`$ は $`S^a_E`$ の違う段にあるので、2 つを含む最も小さい帯は $`S^a_E`$ で、$`\tau(t') = \mathrm{end}(S^a_E)`$ である。

根の行. 2 つの枠の根の列はどちらも $`c_r`$ で、根の行の違いは列 $`c_r`$ の行が $`[\tau(t), \mathrm{end}(S^a_E)) \subseteq (E, \mathrm{end}(S^a_E))`$ のものだけだが、そのような行は無い。$`\tau(t') = \mathrm{end}(S^a_E)`$ なので $`S^a_E = B_L(E)`$ は $`\tau(t')`$ の区切りの最後の 1 つで、その中の列 $`c_r`$ の最も高い行は $`E`$ なので、$`E`$ の $`t'`$ の帯は $`S^a_E`$ である。$`E' \lt E`$ を根の行とし、$`E'`$ と $`E`$ が違う最も高い次数を $`h`$ として、$`M' = B_{h+1}(E')`$（$`E'`$ を含み $`E`$ を含まない最も大きい帯）を置く。$`E'`$ の帯は、どちらの枠でも $`E`$ を含まないので $`M'`$ に含まれる。$`B`$ の水準を $`\ell`$ とすると $`\tau(t) = \mathrm{end}(B_\ell(E))`$ なので、$`\tau(t)`$ は次数 $`\ell - 1`$ より上で $`E`$ と同じ係数を持ち、次数 $`\ell - 1`$ の係数が $`E_{\ell-1} + 1`$ である。$`h \ge \ell - 1`$ なら $`M' = L_{h, E'_h}`$ は $`\tau(t)`$ の区切りで、$`h \lt \ell - 1`$ なら $`M' \subseteq B`$ である。$`\tau(t') = \mathrm{end}(B_L(E))`$ についても $`\ell`$ を $`L`$ に替えて同じである。よって $`M'`$ はどちらの枠でも 1 つの区切りに含まれ、その中の根の行は同じなので、$`E'`$ の帯は同じである。$`\mathrm{Asc}`$ は根の行と $`M(a)|_{\le X}`$ の中の鎖で決まるので、同じである。

(iii) $`\mathcal{K}_{t'} \cap S^a_E`$ は、$`M(u)`$ の列 $`x + w`$（枠 $`a`$ で列 $`x`$ を写した列）の $`S^a_E`$ の中の行である。補題 10.20 から、その行は次の 3 種類である。$`E`$ 以下の行（$`E`$ より下の上がる根の行 $`D'`$ の帯 $`S^a_{D'}`$ は $`E`$ を含まないので、像も $`E`$ より下にある）。列 $`x`$ の行 $`\gamma \in (E, y]`$ の像 $`\kappa^a_E + (-E + \gamma) \le y'`$（(i) から列 $`x`$ の $`(E, \mathrm{end}(S^a_E))`$ の行は $`y`$ 以下である）。写し (b) の行 $`(E, \kappa^a_E]`$。最大は $`y' = \kappa^a_E + (-E + \kappa^t_E)`$ で、これは $`q_t`$ の像の行である。∎

**補題 10.85**（(b) の節点の鎖と (BF1g)）. $`X \gt r`$、$`E \in \mathrm{Asc}^t(X)`$、$`p_E = g^t(X, E)`$ とし、$`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ が $`E \lt D \le \kappa^t_E`$ を満たし、$`(x, D)`$ が $`M(a)`$ にあるとする（(BF1) の $`D`$ はどれもそうである。marker の規則の (M1) から、$`(x, D)`$ は枠 $`a`$ の marker である）。このとき

- (i) $`D \lt \kappa^t_E`$ で、$`D`$ と $`D + 1`$ は $`\mathcal{K}_t`$ の行である。
- (ii) $`V_X`$ は行 $`D`$、$`D + 1`$ に (b) の節点を持つ。$`M(e)`$ の列 $`X + \lambda`$ からの行 $`D`$ の $`P`$ の鎖は、$`M(a)`$ の列 $`X`$ からの行 $`E`$ の $`P`$ の鎖 $`X = d_0, d_1, \ldots, d_{p_E} = r`$ の像の列 $`d_i + \lambda`$ をたどって $`p_E`$ 段で $`(x, D)`$ に着き、そこから $`M(a)`$ の鎖で $`g^a(x, D)`$ 段で $`(c_r, D)`$ に着く。とくに $`D`$ は $`V_X`$ で枠 $`a`$ で上がり、(BF1g) が成り立つ。
- (iii) $`V_X`$ の (b) の節点の行 $`D'`$ で $`D' \notin \mathcal{K}_t`$ のものは、$`V_X`$ で枠 $`a`$ で上がらない。

証明. (i) $`(x, D)`$ は枠 $`a`$ の marker なので、$`P(x, D)`$ は行 $`D`$ にあり、$`(x, D)`$ のすぐ上の節点の行は $`D + \omega^{\mathrm{jump}(D, D)} = D + 1`$ である。$`S_E`$ は水準 2 以上の帯で $`\tau(t)`$ より下にあり、$`D \in S_E`$ なので $`D + 1 \in S_E`$、$`D + 1 \lt \tau(t)`$ である。よって $`D, D + 1 \in \mathcal{K}_t`$ で、$`\kappa^t_E \ge D + 1`$ である。

(ii) $`\mathcal{K}_t`$ の行のはみ出しは 0 なので（14-tp の定義）、$`D, D + 1 \in \mathcal{F}_{\mathcal{K}_t}(p)`$ がどの $`p \ge 0`$ でも成り立つ。18-mkleaf の補題 10.70 の証明の 2 から、鎖の列 $`d_i`$（$`i \lt p_E`$）はどれも行 $`E`$ の marker で、$`g^t(d_i, E) = p_E - i`$ である。補題 10.20 (b)（枠 $`t`$）から、列 $`d_i + \lambda`$ は行 $`D`$、$`D + 1`$ に (b) の節点を持ち（$`i \lt p_E`$）、その父の列は $`\varphi^t(d_{i+1}) = d_{i+1} + \lambda`$ である（10-kk の (M2)）。$`(d_i + \lambda, D)`$ のすぐ上は行 $`D + 1`$ の (b) の節点で、その父は列 $`d_{i+1} + \lambda`$ の行 $`D + 1`$ より下の最も高い節点、つまり行 $`D`$ の節点である（$`i + 1 \lt p_E`$ なら (b) の節点、$`i + 1 = p_E`$ なら列 $`d_{p_E} + \lambda = x`$ の $`(x, D)`$。3.1 から $`M(e)`$ の列 $`x`$ は $`M(a)`$ の列 $`x`$ である）。よって $`P(d_i + \lambda, D) = (d_{i+1} + \lambda, D)`$ である。$`(x, D)`$ からは $`M(a)|_{\le x}`$ の中の鎖で、$`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ から $`g^a(x, D)`$ 段で $`(c_r, D)`$ に着く。

(iii) (ii) と同じく、$`(d_i + \lambda, D')`$ のすぐ上の節点の父は列 $`d_{i+1} + \lambda`$ の、その行より下の最も高い節点である。列 $`d_{i+1} + \lambda`$ の (b) の行は $`\mathcal{F}_{\mathcal{K}_t}(p_E - i - 1)`$ で、$`V_X`$ 側の (b) の行の部分集合なので、行 $`D'`$ の節点が無ければ、その父は行 $`D'`$ より下にあり、$`P`$ は無い。行 $`D'`$ の節点がある間は鎖が続くが、列 $`x`$ に $`(x, D')`$ は無い（$`D' \notin \mathcal{K}_t`$）。どちらでも鎖は列 $`x`$ より右で止まり、$`(c_r, D')`$ に着かない。∎

d5 で、(BF1g) を確かめた $`D`$ のうち $`D = \kappa^t_E`$ のものは 0 個だった（(i) のとおり）。$`D = E`$ は 14 個、$`E \lt D \lt \kappa^t_E`$ は 1088 個だった。(BF1) の残りは、(b) の節点のほかの行（写しの像の行と、行を変えない行）が枠 $`a`$ で上がらないこと（$`r = c_r`$ の $`D = E`$ を除く）である。

**補題 10.86**（$`r = c_r`$ の帯）. $`r = c_r`$ とする。$`E \in \mathrm{Asc}^t(X)`$ について、

- (i) $`\mathcal{D}_E \subseteq \lbrace E \rbrace`$ である。
- (ii) $`E \in \mathcal{D}_E`$ なら、$`S^a_E \subseteq S_E`$ か $`S_E \subsetneq S^a_E`$ のどちらかである（(BF4) か (BF4w)）。
- (iii) (BF4′) が成り立つ。

証明. 2 つの枠の根の行は、どちらも同じ列 $`c_r = r`$ の行で、根の帯は、その行がその列の最も高い行になる帯のうち最も大きいもの（$`\tau`$ で上を切る）である。帯は、2 つが交われば一方が他方を含む。

(i) $`D \in (E, \kappa^t_E] \subseteq S_E`$ が列 $`c_r`$ の行なら、$`E`$ が $`S_E`$ の中で列 $`r`$ の最も高い行であることに反する。

(ii) $`S^a_E`$ と $`S_E`$ はどちらも $`E`$ を含むので、一方が他方を含む。

(iii) $`D \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ の区間 $`(D, \mathrm{end}(S^a_D))`$ が $`(E, \mathrm{end}(S_E))`$ と交わるとする。$`S^a_D \subseteq S_E`$ なら、$`D`$ は $`S_E`$ の中の列 $`c_r`$ の行なので $`D \le E`$ である。$`D \lt E`$ なら、交わることから $`E \in S^a_D`$ で、$`E \gt D`$ が $`S^a_D`$ の中の列 $`c_r`$ の行になり、$`D`$ が最も高いことに反する。よって $`D = E`$ である。$`S_E \subsetneq S^a_D`$ なら、$`E \in S^a_D`$ から $`E \le D`$ である。$`D \in S_E`$ なら $`D \le E`$ で $`D = E`$、$`D \notin S_E`$ なら $`D \ge \mathrm{end}(S_E)`$ で、2 つの区間は交わらない。どちらでも $`D = E`$ で、$`E \le D \le \kappa^t_E`$ である。∎

数値では、$`r = c_r`$ の組の $`\mathcal{D}_E`$ はどれも $`\lbrace E \rbrace`$、$`r \lt c_r`$ の組の $`\mathcal{D}_E`$ の行はどれも $`(E, \kappa^t_E)`$ の中だった（d5 で 14 個と 1088 個）。

$`r \lt c_r`$ の場合の (BF4)、(BF4′) の (RR) への帰着（補題 10.87–10.89）と、(BF1b) の帰着（補題 10.91、10.92）は、[20-rr.md](20-rr.md) に分けた。

**補題 10.90**（上がる行は列 $`x`$ を通る）. $`V_X`$ の行 $`\gamma`$ が枠 $`a`$ で上がるなら、$`\gamma \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ である。さらに、ある $`E \in \mathrm{Asc}^t(X)`$ で $`\gamma \in (E, \mathrm{end}(S_E))`$ なら、$`E \lt \gamma \le \kappa^t_E`$ で、$`\gamma`$ は $`V_X`$ の (b) の節点の行である。

証明. 上がるとき、$`(X + \lambda, \gamma)`$ からの行 $`\gamma`$ の $`P`$ の鎖は $`(c_r, \gamma)`$ に着く。区画 1 の列 $`(x, X + \lambda]`$ の節点の父の列は、どの種類（(a) の像、(b)、根、動かない行、行 $`\tau(t)`$ 以上の行）でも $`\varphi^t`$ の像なので、$`[x, X + \lambda] \cup [0, r)`$ に入る（3.1、13-tie の (U)）。鎖の列は減っていき、$`c_r \in [r, x)`$ なので、鎖は $`[0, r)`$ に入る前に列 $`x`$ を通る。つまり $`(x, \gamma)`$ があり、そこからの鎖が $`(c_r, \gamma)`$ に着く。3.1 から $`M(e)|_{\le x} = M(a)|_{\le x}`$ なので、$`(x, \gamma)`$ は $`M(a)`$ で枠 $`a`$ の marker で、$`\gamma`$ は根の行なので $`\gamma \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ である。

後半. $`\gamma \in S_E`$ は $`\tau(t)`$ より下で、$`(x, \gamma)`$ は $`M(a)`$ の節点なので $`\gamma \in \mathcal{K}_t \cap S_E`$、よって $`\gamma \le \kappa^t_E`$ である。補題 10.20 から、$`V_X`$ の $`(E, \kappa^t_E]`$ の行は (b) の節点の行だけである（(a) の像は $`\kappa^t_E`$ より上に移る）。∎

よって (BF1) の残りは次の 2 つである。

> (BF1a) $`V_X`$ で上がる行は、どれもある $`E \in \mathrm{Asc}^t(X)`$ の $`[E, \mathrm{end}(S_E))`$ に入る。
>
> (BF1b) $`r \lt c_r`$ なら $`\mathrm{Asc}^a_{\mathrm{mk}}(x) \cap \mathrm{Asc}^t(X) = \emptyset`$ である（補題 10.91 で (CRE) に帰着する）。

d5 で、$`V_X`$ の行のうち (a) の像と動かない行（種類 plain）で、鎖が列 $`x`$ を通るものは 418 個で、どれも動かない行だった。そのうち 97 個は、$`M(a)`$ の列 $`X`$ からの元の鎖が列 $`r`$ に着かない。区画 1 では、元の列に無い (b) の節点を通って鎖が続くことがあるためである。どれも上がらなかった。

**補題 10.98**（(BF1a)）. $`r \lt c_r`$ なら (RR) を仮定する。このとき (BF1a) が成り立つ。

列 $`c \in [r, X]`$ と行 $`\gamma`$ について、$`\gamma`$ が $`M(a)`$ の列 $`c`$ の行で、どの $`E \in \mathrm{Asc}^t(c)`$ についても $`\gamma \notin [E, \mathrm{end}(S_E))`$ のとき、$`\gamma`$ は列 $`c`$ で動かないと言う。$`V_X`$ の行で、どの $`[E, \mathrm{end}(S_E))`$（$`E \in \mathrm{Asc}^t(X)`$）にも入らないものは、列 $`X`$ で動かない行の像である（(a) の像と (b) の行はその区間に入る。$`\tau(t)`$ 以上の行は 13-tie の (U) から動かない）。よって、列 $`X`$ で動かない行 $`\gamma`$ について、$`V_X`$ の行 $`\gamma`$ が枠 $`a`$ で上がらないことを示せばよい。

証明. 1. 列 $`x`$ の $`q_t`$ より上. $`M(a)`$ で $`v(q_t) = v(\rho_t)`$ で、$`q_t^+`$ と $`\rho_t^+`$ は共通の父 $`P(q_t) = P(\rho_t)`$ を持ち、行も等しい（18-mkleaf の補題 10.94）。値は $`v(u^+) = v(u) - v(\pi(u^+))`$ なので、$`q_t^+`$ と $`\rho_t^+`$ の値も等しい。探し方の 1 歩目は父に移って同じ天井で登るので、$`q_t^+`$ と $`\rho_t^+`$ からの探し方は同じ節点をたどり、$`P(q_t^+) = P(\rho_t^+)`$ である。これを繰り返すと、列 $`x`$ の $`q_t`$ より上の節点と列 $`r`$ の $`\rho_t`$ より上の節点は、下から順に同じ行と同じ父を持つ。(HB) から $`\rho_t^+`$ の行は $`\tau(t)`$ 以上なので、列 $`x`$ の行が $`\tau(t)`$ 以上の節点 $`(x, \gamma)`$ では、$`P(x, \gamma)`$ は列 $`r`$ より左にあり、$`(x, \gamma)`$ は枠 $`a`$ の marker でない。

2. 鎖を写す. $`\gamma`$ を列 $`X`$ で動かない行とし、$`V_X`$ の行 $`\gamma`$ が上がると仮定する。補題 10.90 から $`\gamma \in \mathrm{Asc}^a_{\mathrm{mk}}(x)`$ で、$`M(e)`$ の行 $`\gamma`$ の $`P`$ の鎖は、列 $`d_0 + \lambda \gt d_1 + \lambda \gt \cdots \gt d_m + \lambda = x`$（$`d_0 = X`$、$`d_m = r`$）の行 $`\gamma`$ の節点 $`n_0, \ldots, n_m`$ を通る。$`i \lt m`$ について、$`\gamma`$ が列 $`d_i`$ で動かず $`n_i`$ が $`(d_i, \gamma)`$ の像なら、$`P(d_i, \gamma) = (d_{i+1}, \gamma)`$ で、$`i + 1 \lt m`$ なら $`\gamma`$ は列 $`d_{i+1}`$ でも動かないことを示す。

- $`n_i^+`$ は $`(d_i, \gamma)^+`$ の像で、行は同じである。写し (b) の行は $`E \in \mathrm{Asc}^t(d_i)`$ の $`(E, \kappa^t_E]`$ にあり、$`E \lt \gamma`$ なら $`\gamma \ge \mathrm{end}(S_E)`$ なのでそれより下、$`E \gt \gamma`$ なら $`(d_i, E)`$ は $`(d_i, \gamma)^+`$ と同じか上にあるので、$`n_i`$ のすぐ上には来ない。$`(d_i, \gamma)^+`$ の行が $`(E', \mathrm{end}(S_{E'}))`$ に入れば、$`\gamma \lt E' \lt \mathrm{row}((d_i, \gamma)^+)`$ となって $`(d_i, E')`$ が間に来るので、その行は動かない。補題 10.20 と (U) から、$`n_i^+`$ の父の列は $`\varphi^t(\mathrm{col}\,P(d_i, \gamma))`$ である。
- 事実 10.1 を $`M(e)`$ に使う：$`\pi(n_i^+) = n_{i+1}`$ は $`n_i`$ と同じ行にあるので、$`\mathrm{row}(n_i^+) = \gamma + 1`$ である。よって $`\mathrm{row}((d_i, \gamma)^+) = \gamma + 1`$ で、事実 10.1 を $`M(a)`$ に使うと $`P(d_i, \gamma)`$ は行 $`\gamma`$ にある。その列 $`c'`$ は $`\varphi^t(c') = d_{i+1} + \lambda \ge x`$ を満たすので $`c' = d_{i+1}`$ である。
- $`i + 1 \lt m`$ で、$`\gamma \in [E, \mathrm{end}(S_E))`$、$`E \in \mathrm{Asc}^t(d_{i+1})`$ とする。$`E \le \gamma`$ なので、`P_rowShadow`（[OmegaY/Geometry/RowShadow.lean](https://github.com/koteitan/wy-wo-por/blob/main/OmegaY/Geometry/RowShadow.lean)）を $`P(d_i, \gamma) = (d_{i+1}, \gamma)`$ に使うと、$`(d_i, E)`$ があって行 $`E`$ の鎖が $`(d_{i+1}, E)`$ を通って $`r`$ に着く。よって $`E \in \mathrm{Asc}^t(d_i)`$ で、$`\gamma`$ が列 $`d_i`$ で動かないことに反する。$`\gamma`$ が列 $`d_{i+1}`$ で動かないので、$`V_{d_{i+1}}`$ の行 $`\gamma`$ の節点 $`n_{i+1}`$ は $`(d_{i+1}, \gamma)`$ の像である。

$`i`$ についての帰納法で、$`M(a)`$ の行 $`\gamma`$ の $`P`$ の鎖は $`(X, \gamma)`$ から $`(r, \gamma)`$ に着く。

3. 矛盾. $`(x, \gamma)`$ は枠 $`a`$ の marker なので、1 から $`\gamma \lt \tau(t)`$ である。$`\gamma`$ は枠 $`a`$ の根の行なので、$`S^a_\gamma`$ は $`B_2(\gamma)`$ を含み、$`B_2(\gamma)`$ には列 $`c_r`$ の $`\gamma`$ より上の行が無い。$`\gamma`$ が $`t`$ の根の行であることを示す。

- $`B_2(\gamma)`$ の列 $`r`$ の行で $`(\gamma, \tau(t))`$ に入るものは無い。$`r = c_r`$ なら上のとおりである。$`r \lt c_r`$ なら、そのような行は $`S^a_\gamma \subseteq [0, \tau(a))`$ にも入るので、(RR) から列 $`c_r`$ の行になり、矛盾する。
- $`\gamma`$ を含む $`\tau(t)`$ の区切りの水準は 2 以上である。水準 1 の区切りは $`\tau(t)`$ の有限の部分から来る。事実 10.1 から、それがあるのは $`\rho = \mathrm{row}(\rho_t)`$ が $`y = \mathrm{row}(q_t)`$ に等しく $`\tau(t) = y + 1`$ のときで、水準 1 の区切りの行は $`B_2(y) \cap [0, y]`$ である。$`\gamma \lt y`$ なら $`\rho = y`$ は $`B_2(\gamma)`$ の列 $`r`$ の $`\gamma`$ より上の行で、前の項目に反する。$`\gamma = y`$ なら $`(x, \gamma) = q_t`$ が marker で、$`P(q_t)`$ は列 $`c_r`$ 以上にある。$`P(q_t)`$ は $`q_t`$ からの探し方で $`\rho_t`$ より後に訪れるので列は $`r \le c_r`$ 以下で、$`r = c_r`$、$`P(q_t) = (c_r, \gamma) = \rho_t`$ となるが、$`v(P(q_t)) \lt v(q_t) = v(\rho_t)`$ に反する。

よって $`B_2(\gamma)`$ は $`\tau(t)`$ の区切りの中にあり、その中の列 $`r`$ の最も高い行は $`\gamma`$ なので、$`\gamma`$ は $`t`$ の根の行である。2 から $`\gamma \in \mathrm{Asc}^t(X)`$ で、$`\gamma \in [\gamma, \mathrm{end}(S_\gamma))`$ は、$`\gamma`$ が列 $`X`$ で動かないことに反する。∎

数値（d5、$`k \le 1`$）では、$`M(e)`$ の鎖が列 $`x`$ に着く動かない行（$`k = 0`$ で 154 個、$`k = 1`$ で 324 個）は、どれも 2 のとおり元の鎖を写したもので、元の鎖は $`(r, \gamma)`$ に着いた。そのうち鎖が $`c_r`$ まで着くもの（97 個、220 個）は、どれも $`\gamma`$ が $`t`$ の根の行でも枠 $`a`$ の根の行でもなかった。

### 3.3 帰着

**命題 10.81**（(★) の帰着）. (B) の場合で、$`X`$ について (B0)、(BF0)、(BF1)、(BF1g)、(BF4)、(BF4′) が成り立つとする。(BF4w) が起こらなければ $`\tau(t') = \tau(t)`$、起これば (BF2) を仮定する。このとき $`X`$ の (★) が成り立つ。

証明. まず (BF4w) が起こらないとする。$`E \in \mathrm{Asc}^t(X)`$ を 1 つ取り、$`p = p_E`$、$`\kappa = \kappa^t_E`$、$`J = (E, \mathrm{end}(S_E))`$ とする。$`D \in \mathcal{D}_E`$ ごとに、補題 10.20（枠 $`a`$）の区間 $`Z_D = (D, \kappa^a_D]`$（写しの節点が入る）と $`W_D = (\kappa^a_D, \mathrm{end}(S^a_D))`$（像が入る）を置く。$`J`$ の上の写像 $`\psi`$ を、$`\gamma \in (D, \mathrm{end}(S^a_D))`$ なら $`\psi(\gamma) = \kappa^a_D + (-D + \gamma) \in W_D`$、それ以外なら $`\psi(\gamma) = \gamma`$ と定める。補題 10.20 から、上がる根の行の区間 $`(D, \mathrm{end}(S^a_D))`$ どうしは交わらず、(BF4) からどれも $`J`$ の中にある。$`\psi`$ は順序を保ち、$`J`$ は $`\psi(J)`$ と $`Z_D`$（$`D \in \mathcal{D}_E`$）に分かれる。

次の事実を使う。水準 $`L`$ の帯 $`S = [\beta, \beta + \omega^{L-1})`$ の 2 つの行 $`\delta = \beta + \delta_1`$、$`\delta' = \beta + \delta'_1`$ と、$`\mathrm{end}(S)`$ 以上の行 $`\gamma = \beta + \gamma_1`$ について、$`\gamma_1 \ge \omega^{L-1}`$ で $`\delta_1, \delta'_1 \lt \omega^{L-1}`$ なので、$`-\delta + \gamma = \gamma_1 = -\delta' + \gamma`$ である。同じく、$`\delta + \zeta \ge \mathrm{end}(S)`$ なら $`\delta + \zeta = \beta + \zeta = \delta' + \zeta`$ である。(∗)

1. 境界の列. $`M(u)`$ の列 $`x + w`$ は、枠 $`a`$ で列 $`x`$ を写した列である。$`\psi`$ は行を下げないので、$`\tau(t)`$ 以上の行は $`\tau(t)`$ より下に来ない。(BF4′) から、$`J`$ と交わる上がる区間は $`D \in \mathcal{D}_E`$ のものだけである。よって $`\mathcal{K}_{t'} \cap J = \psi(\mathcal{K}_t \cap J) \cup \bigcup_{D} (\mathcal{F}_{\mathcal{B}_1}(g^a(x, D)) \cap Z_D)`$ である。$`D`$ 自身は動かないので $`D \in \mathcal{K}_{t'}`$、補題 10.19 (i) から $`E \in \mathcal{K}_t \cap \mathcal{K}_{t'}`$ である。
2. はみ出し. $`\gamma \in J`$ について $`\mathrm{ex}_{\mathcal{K}_{t'}}(\psi(\gamma)) = \mathrm{ex}_{\mathcal{K}_t}(\gamma)`$ である。どちらの床も $`E`$ 以上なので、$`J`$ の中で比べればよい。$`\gamma \in (D, \mathrm{end}(S^a_D))`$ なら、$`\mathcal{K}_t \cap (D, \gamma]`$ が空のとき 2 つの床は $`D`$ と $`\kappa^a_D`$（1 の写しの最大）、空でないとき $`\delta`$ と $`\psi(\delta)`$ で、どちらも $`-\psi(\delta) + \psi(\gamma) = -\delta + \gamma`$ の形である。$`\gamma`$ がどの区間にも入らないとき、床 $`\delta`$ がある $`S^a_D`$ の中にあれば、$`\mathcal{K}_{t'}`$ の床は同じ $`S^a_D`$ の中の行で、(∗) からはみ出しは同じである。そうでなければ床は同じである。また $`\gamma \in Z_D`$ では、$`D \in \mathcal{B}_1`$（補題 10.19 (i)）と 1 から $`\mathcal{K}_{t'} \cap [D, \gamma] = \mathcal{F}_{\mathcal{B}_1}(g^a(x, D)) \cap [D, \gamma]`$ なので、補題 10.38 から $`\mathrm{ex}_{\mathcal{K}_{t'}}(\gamma) = \max(\mathrm{ex}_{\mathcal{B}_1}(\gamma) - g^a(x, D), 0)`$ である。よって $`\mathcal{F}_{\mathcal{K}_{t'}}(p) \cap Z_D = \mathcal{F}_{\mathcal{B}_1}(g^a(x, D) + p) \cap Z_D`$、$`\mathcal{F}_{\mathcal{K}_{t'}}(p) \cap \psi(J) = \psi(\mathcal{F}_{\mathcal{K}_t}(p) \cap J)`$ である。
3. $`\kappa`$ と像. $`\mathcal{K}_t \cap (\kappa, \mathrm{end}(S_E))`$ は空なので、1 から $`\kappa^{t'}_E`$ は、$`\kappa = D \in \mathcal{D}_E`$ なら $`\kappa^a_D`$、そうでなければ $`\psi(\kappa)`$ である。どちらでも、$`J`$ の中の $`\kappa`$ 以下の部分の像は $`(E, \kappa^{t'}_E] = \psi((E, \kappa]) \cup \bigcup_D Z_D`$ である（$`D \le \kappa`$ なので $`Z_D \subseteq (E, \kappa^{t'}_E]`$）。$`\zeta \gt 0`$、$`E + \zeta \in S_E`$ なら $`\psi(\kappa + \zeta) = \kappa^{t'}_E + \zeta`$ である。$`\kappa + \zeta`$ が $`\kappa`$ を含む区間 $`(D, \mathrm{end}(S^a_D))`$、または $`\kappa = D`$ の区間に入れば $`\psi`$ の式から、入らなければ $`\psi(\kappa + \zeta) = \kappa + \zeta`$ で、(∗) から $`\kappa + \zeta = \kappa^{t'}_E + \zeta`$ である（$`\kappa`$ がどの区間にも入らず $`\kappa \notin \mathcal{D}_E`$ なら $`\kappa^{t'}_E = \kappa`$ である）。
4. 行の比較. $`J`$ の中で、$`V_X`$ の行は $`\mathcal{F}_{\mathcal{K}_t}(p) \cap (E, \kappa]`$ と $`\kappa + (-E + y)`$（$`y`$ は列 $`X`$ の行で $`y \in S_E`$、$`y \gt E`$）である。(BF1) から $`V_X`$ の $`J`$ の中の上がる根の行は $`\mathcal{D}_E`$ なので、補題 10.20（枠 $`a`$）と (BF1g) から、$`V^a_X \cap J`$ は $`\psi(V_X \cap J)`$ と $`\mathcal{F}_{\mathcal{B}_1}(p + g^a(x, D)) \cap Z_D`$ の和である。2、3 から、これは $`\mathcal{F}_{\mathcal{K}_{t'}}(p) \cap (E, \kappa^{t'}_E]`$ と $`\kappa^{t'}_E + (-E + y)`$ の和で、(BF0) から $`V'_X \cap J`$ である。
5. 区間の外. (BF4) から、上がる区間はどれもある $`J`$ の中にある。よって $`V_X`$ の行のうち、どの $`J`$ にも入らないもの（$`\tau(t)`$ 以上の行を含む）は $`\Psi^a`$ で動かない。それは列 $`X`$ の行そのもので、(BF0) と $`\tau(t') = \tau(t)`$ から $`V'_X`$ でも同じ行である。
6. 父の列. 像の節点：$`V_X`$ の節点の父の列は $`\varphi^t(c)`$（$`c`$ は源の父の列）で、$`\Psi^a`$ はそれを $`\varphi^a`$ で移す。$`c \ge r`$ なら $`\varphi^t(c) = c + \lambda \ge x \gt c_r`$ で、$`\varphi^a(c + \lambda) = c + \lambda + w = \varphi^{t'}(c)`$ である。$`c \lt r \le c_r`$ ならどれも動かない。写しの節点：$`t`$ の (b) の節点の父の列 $`\varphi^t(\mathrm{col}\,P(X, E))`$ は $`\varphi^{t'}(\mathrm{col}\,P(X, E))`$ に移る。$`Z_D`$ の $`\Psi^a`$ の (b) の節点の父の列は $`\varphi^a(\mathrm{col}\,P(X + \lambda, D))`$ で、3.2 の注意から $`\mathrm{col}\,P(X + \lambda, D) = \varphi^t(\mathrm{col}\,P(X, E))`$ なので、これも $`\varphi^{t'}(\mathrm{col}\,P(X, E))`$ で、右辺の $`t'`$ の (b) の節点の父の列と同じである。

(BF4w) の場合. $`r = c_r`$、$`D = E`$、$`S_E \subsetneq S^a_E`$ とし、(BF0) から $`t'`$ の帯は $`S^a_E`$ である。(BF2) から $`\kappa^{t'}_E = \kappa^a_E + (-E + \kappa)`$ である。$`\Psi^a`$ は $`Z_E = (E, \kappa^a_E]`$ に $`\mathcal{F}_{\mathcal{B}_1}(p + g^a(x, E))`$ を入れ、$`V_X`$ の行 $`\gamma \in (E, \mathrm{end}(S^a_E))`$ を $`\kappa^a_E + (-E + \gamma)`$ に移す。$`V_X`$ のその範囲の行は、$`\mathcal{F}_{\mathcal{K}_t}(p) \cap (E, \kappa]`$、$`\kappa + (-E + y)`$（$`y \in S_E`$）、$`S_E`$ より上で $`S^a_E`$ の中の列 $`X`$ の行 $`y`$（$`t`$ の写しでは動かない）である。右辺では、$`S^a_E`$ の行 $`y \gt E`$ は $`\kappa^{t'}_E + (-E + y)`$ に移る。$`y \in S_E`$ なら $`(-E + \kappa) + (-E + y) = -E + (\kappa + (-E + y))`$ から両辺は等しい。$`y \notin S_E`$ なら $`-E + y \ge \omega^{L-1}`$（$`L`$ は $`S_E`$ の水準）で、$`-E + \kappa \lt \omega^{L-1}`$ なので $`(-E + \kappa) + (-E + y) = -E + y`$ で、やはり等しい。写しの部分は 2 と同じ計算である。∎

## 4. 数値

[tools/kk-bcase.cjs](../tools/kk-bcase.cjs)（$`k = 0, 1`$、$`m \le 3`$）で数えた。(★) は (TP″$`_{\mathrm{mk}}`$) の前提が成り立つ組で $`X = r, \ldots, q_0 - \lambda`$ のすべての列を比べ、$`q = q_0 + w`$ も確かめた。帯の事実は、$`m = 1`$ の最初の区画の列 $`X \in (r, x)`$ と、$`q_0 - \lambda \ge x`$ の組の列 $`X \in [x, q_0 - \lambda]`$ で数えた。

| 標本 | (B) の $`(a, x)`$ | (★) の $`(a, x, m)`$ | 列 $`X`$（(BF0)、(BF1)） | 根の行 $`E`$（(BF2)） | 上がる $`D`$（(BF1g)、(BF4)、(BF4′)） | (BF4w) | $`\tau(t') \ne \tau(t)`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 幅優先 3000 個 | 320 | 904 | 932 | 984 | 770 | 0 | 0 |
| d5 | 430 | 1169 | 2125 | 2129 | 1102 | 0 | 0 |
| d6-1 | 727 | 1625 | 4251 | 4370 | 4070 | 2 | 1 |
| d7-1 | 929 | 1838 | 5242 | 6127 | 10255 | 10 | 3 |

数は確かめた組で、外れは無かった。(B0) の $`r \le c_r`$ と $`\rho_{t'} = \rho_t`$ もすべての組で成り立った。$`\tau(t') \ne \tau(t)`$ の組はどれも $`r = c_r`$ で、(BF4w) が起こった（d6-1 の例：$`z = (1,5,34,113,284,688,221,383,777,1879,437)`$、$`k = 0`$、$`x = 4`$、$`r = c_r = 1`$、$`\tau(t) = \omega^2 + \omega`$、$`\tau(t') = \omega^3`$、$`E = \omega^2`$、$`S_E = [\omega^2, \omega^2 + \omega)`$、$`S^a_E = [\omega^2, \omega^3)`$）。$`r = c_r`$ では $`t`$ の鎖と $`a`$ の鎖の行き先が同じ列なので、$`D = E`$ が起こる（d5 で 14 個、d6-1 で 93 個。そのうち帯が広いのが (BF4w)）。

## 5. 残り

- (BF1a) は補題 10.98 で (RR) から示した。(BF1) の (b) の節点の部分と (BF1g) は補題 10.85 で、上がる行が $`\mathrm{Asc}^a_{\mathrm{mk}}(x)`$ に入り、帯の中では (b) の行であることは補題 10.90 で示した。
- 標準形の $`a`$ の山での (NC)（21-nc の (Cr) の場合で、$`T(u^-)`$ が列 $`f`$ をまたぐもの（系 10.107）。合法な列一般では (NC) も (RR) も偽）。(RS)、(MG)、(CRE) は合法な列一般では外れるので使わない（20-rr §3）。$`r \lt c_r`$ の (BF4)、(BF4′) は補題 10.88 で、(BF1a) は補題 10.98 で (RR) に帰着し、(RR) は 20-rr の補題 10.100 で (NC) に帰着した。(BF1b) は 20-rr の補題 10.99 で示した（$`r = c_r`$ は補題 10.86）。(BT) は補題 10.96 で示した（$`\tau(t') = \tau(t)`$ と (BF0) が (BF4w) の場合を除いて出る）。
- (BF2) と、(BF4w) の場合の (BF0) は、補題 10.97 で示した（(BF2) は命題 10.81 では (BF4w) の場合にだけ使う）。
- (B) の場合の残りは、これで (★) の帯の事実だけである（山が組み立てられることは、$`t'`$ が Legal なので WO-PTO-Lean の `build_total` から出る。18-mkleaf §1）。
