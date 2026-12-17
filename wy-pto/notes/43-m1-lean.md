# (M1) の Lean への移植（41-lean の続き）

[41-lean.md](41-lean.md) の §7 の続き。10-kk の命題 10.9 の (M1) と命題 10.14 を Lean に移した記録。

**`HypM1 ⇐ HypM1h`（2026-12-17 21:00、Lean で示した）.** 水準 2 の (M1) の項目は [WyPto/Cmp/M1Level2.lean](../WyPto/Cmp/M1Level2.lean) の `m1Level2` で示した（命題 10.9 の (M1)）。項目の元の領域を $`S`$、根の列の $`S`$ の最上の節点の高さを $`h_\rho`$、列 $`x`$ の $`S`$ の最上の節点の高さを $`h_x`$、写しの番号を $`i`$、$`\Delta = (h_\kappa - h_\rho)\, i`$ と置く。(M1) の項目では公式の規則が上がり、marker の規則は上がらないので、節点 $`u = (x, \rho)`$ があって根に届かない。とくに $`h_\rho \ge 1`$（$`h_\rho = 0`$ なら参照の行が $`\rho`$ 自身になり、二つの判定が一致する）。高さ $`j \in [h_\rho, h_x]`$ の列 $`x`$ の節点の左端の列を $`p_j`$ とすると、二つの出力は高さ $`h_\rho`$ より下で一致し、その上では

```math
\begin{aligned}
\text{marker}:&\ \bigl(T[h_\rho + t],\ p_{h_\rho + t}\bigr)\quad (0 \le t \le h_x - h_\rho),\cr
\text{official}:&\ \bigl(T[h_\rho + t],\ p_{h_\rho + \max(0,\, t - \Delta)}\bigr)\quad (0 \le t \le h_x - h_\rho + \Delta)
\end{aligned}
```

になる（$`T`$ は項目の行き先の領域）。$`p`$ は増えない（`parent_column_le_left`）ので、marker の出力は等しいか (E) で小さい（`stairs_emitLe`）。使った部品：`region2_step`（水準 2 の帯の中で上の節点の行は係数 0 が 1 増える）、`inRegion2_between`、`region2_run`、`colRun`（帯の中の列の節点は高さ $`h_\rho`$ から $`h_x`$ まで切れ目なく並ぶ）、`emitLe_of_pointwise`。$`\Delta \ge 0`$ は公式の側の (MD) の `md_source`（$`\tau`$ より下の領域で $`h_\rho \lt h_\kappa`$）から出る。届く項目の元の領域が $`\tau`$ より下にあることは `reach_lt`（[WyPto/Cmp/M1Top.lean](../WyPto/Cmp/M1Top.lean)）。

これで頂上の定理は `omegaType_eq_weak_of_Rmk_M1h_TR`（[WyPto/Cmp/M1Top.lean](../WyPto/Cmp/M1Top.lean)、公理は propext、Classical.choice、Quot.sound だけ）になり、残る葉は `HypRmk`、`HypM1h`（水準 3 以上の (M1) の項目、命題 10.14）、`HypTRw` の 3 つ。

**`HypM1h ⇐ HypS2`（2026-12-17 21:35、Lean で示した）.** 水準 3 以上の (M1) の項目を [WyPto/Cmp/M1High.lean](../WyPto/Cmp/M1High.lean) と [WyPto/Cmp/M1Final.lean](../WyPto/Cmp/M1Final.lean) で示した（命題 10.14）。項目の水準を $`d \ge 3`$、元の領域を $`S`$、根の列の $`S`$ の最上の節点を $`\rho = (c_r, C)`$、$`u = (x, C)`$、$`C`$ の係数 0 を 1 増やした行を $`C^{+}`$ と置く。

- `reach_aligned`：marker の実行で届く項目は、下が切られていなければ、元の領域と行き先の領域が等しいか、元の領域に根の列の節点が無い。場合 2 の持ち上げ $`\Delta = (h_\kappa - h_\rho)\, i`$ が負でないこと（`md_source`）を使う。(M1) の項目では marker の実行が場合 1 を通るので、clean な元もずれも下の切り口も無く（`m1_item_shape`）、元と行き先が等しい。
- `descent`：(M1) の項目の子のうち、高さ $`h_\rho`$ 未満のものは 2 つの実行で同じ項目で、帰納法の仮定（水準の低い (M1) の項目）で等しいか (E) になる。高さ $`h_\rho`$ の子は、marker では場合 1、公式では $`u`$ の clean な写し（場合 4）になる。水準 $`d - 1, \ldots, 2`$ を下りても、毎回この子だけが違う。水準 2 で（`descent2`）高さ $`j`$ の列 $`x`$ の節点の左端の列を $`p_j`$、境界の列の帯の最上の節点の高さを $`h_B`$、$`u`$ の世代の数を $`g`$ とすると、$`p_{h_\rho} = \mathrm{col}\,\pi(u)`$ で、出力は

```math
\begin{aligned}
\text{marker}:&\ \bigl(T[j],\ p_j\bigr)\quad (h_\rho \le j \le h_x),\cr
\text{official}:&\ \bigl(T[j],\ \mathrm{col}\,\pi(u)\bigr)\quad (h_\rho \le j \le h_B + g)
\end{aligned}
```

になる。$`h_x = h_\rho`$ なら marker の出力は公式の出力の真の先頭部分で、(E) で小さい（(HB) を使う）。$`h_x \gt h_\rho`$ なら高さ $`h_\rho + 1`$ で (E) で小さい（(S$`_2`$) を使う）。
- (HB) $`h_\rho + 1 \le h_B + g`$（`hb_of_boundary`）：境界の列は根の列の $`\tau`$ より下のすべての行に節点を持つ（`boundaryRootRowsHolds`）ので $`h_B \ge h_\rho`$。区画が 1 以上なら $`x \gt c_r`$（`ctxAt_cols`）なので $`g \ge 1`$（`generations_ge`）。
- (S$`_2`$)（葉 `HypS2`）：節点 $`(x, C^{+})`$ があれば、その左端の列は $`\mathrm{col}\,\pi(u)`$ より左にある。

水準は帰納法でまとめた（水準 2 は `m1Level2`）。これで頂上の定理は `omegaType_eq_weak_of_Rmk_S2_TR`（[WyPto/Cmp/M1Final.lean](../WyPto/Cmp/M1Final.lean)、公理は propext、Classical.choice、Quot.sound だけ）になり、残る葉は `HypRmk`、`HypS2`、`HypTRw` の 3 つ。

葉 `HypS2` の数の確認：上の標本で水準 3 以上の (M1) の項目は 30 個（水準 3 が 18、水準 4 が 6、水準 5 が 6）、値 1〜7 の長さ 5 の列の全部では 6 個（水準 3）あり、どれでも節点 $`(x, C^{+})`$ は無かった。つまり (S$`_2`$) はこれらで空虚に成り立つ。

**最初の違いの仮定（2026-12-17 21:45）.** `diagramO_mtLt`（[WyPto/Cmp/Mono.lean](../WyPto/Cmp/Mono.lean)）の各列の比較に、「列 $`X`$ より左の列は 2 つの規則で同じ列になる」（`AgreeBefore`）という仮定を足した。2 つの出力の最初の違いの列 $`X`$ では、これが成り立つからである。この仮定を `HypE`、`HypM1`、`HypM1h`、`HypS2` に通した。したがって葉 `HypS2` は、10-kk の命題 10.14 の場合 $`N \ge 1`$ と同じ仮定（$`X^*`$ が最初の違いの列）の下の主張になった。命題 10.14 の証明では、upper の節点の左端は下の節点の父なので（`upper_step`）$`\pi(x, C^{+}) = P(x, C)`$ で、(S$`_2`$) は $`\mathrm{col}\,P(x, C) \lt \mathrm{col}\,\pi(x, C)`$ と同じである。$`P(x, C)`$ が列 $`c_r`$ より左なら成り立ち、列 $`c_r`$ にあれば $`(x, C)`$ が marker になって (M1) に反する。残る場合 $`P(x, C) = \pi(x, C) = (c^1, C)`$ は、補題 10.13 で列 $`c^1 + iw \lt X^*`$ が 2 つの規則で違うことになり、`AgreeBefore` に反する。Lean に移すには、補題 10.12（帯の鎖の上の判定が一致し、帯 $`I`$ が 2 つの実行で項目 $`(I, I, \bot, 0, 0)`$ になる）と補題 10.13 が要る。

数の確認（Lean の `#eval`）：上の標本で、水準 3 以上の (M1) の項目 30 個のすべてで $`u = (x, C)`$ は列 $`x`$ の最上の節点だった（値が 1）。水準 2 の (M1) の項目 42 個でも節点 $`(x, C^{+})`$ は無かった（30 個は $`u`$ が最上、12 個は $`u`$ の上の節点が別の帯にある）。値 1〜7 の長さ 5 の列の全部でも同じだった（水準 2 が 18 個、水準 3 が 6 個、どれも $`u`$ が最上）。

**(S$`_2`$) を Lean で示した（2026-12-17 22:17）.** [WyPto/Cmp/S2.lean](../WyPto/Cmp/S2.lean) の `s2At_of_agree` で、列 $`X`$ についての強い帰納法で示した（命題 10.14 の場合 $`N \ge 1`$）。列 $`X`$ の区画を $`i \ge 1`$、幅を $`w = x_0 - c_r`$ と置く。節点 $`(x, C^{+})`$ があり、その左端 $`l`$ の列が $`u`$ の公式の左端 $`l'`$ の列以上だと仮定して、矛盾を導く。

- `upper_in_row`：水準 2 の領域の中で、$`(x, C^{+})`$ は列 $`x`$ で $`u`$ の次の節点である（`next_in_region2`、`colRun` から）。`build_steps` と `region2_step` から $`l = P(u)`$（`weakParent`）で、$`l`$ は行 $`C`$ の実の節点である。
- $`C`$ の係数 0 は正である（0 なら参照行が $`C`$ になり、$`u`$ が根に届くので marker が上る）。参照行を $`Z`$、参照の節点を $`a = (x, Z)`$ と置く。$`a`$ の上の節点は $`u`$ なので、同じく $`l' = P(a)`$ で、$`l'`$ は行 $`Z`$ の節点である。
- (M2)（`mkCleanLeft_le`）で $`\mathrm{col}\,l \le \mathrm{col}\,l'`$ なので、$`l`$ と $`l'`$ はどちらも列 $`c^1`$ にある。$`a`$ は根に届き、$`u`$ は届かないので、$`c_r \lt c^1 \lt x`$ である。
- 列 $`X' = c^1 + iw`$ は区画 $`i`$ にあり、$`x_0 \le X' \lt X`$ である（`blockOf_at`）。帰納法の仮定から $`X'`$ で (S$`_2`$) が成り立つ。`m1_of_S2At` から、$`X'`$ で (M1) が成り立ち、水準 3 以上の (M1) の項目では marker の出力が (E) で真に小さい。`AgreeBefore` から 2 つの規則の $`X'`$ の列は等しいので、出力も等しい（出力が (E) で小さければ列も小さいから）。出力が等しいと、届くすべての項目で出力が等しい（`reach_eq`：`flatten_parts_eq` で子ごとに分ける）。
- 補題 10.12（`chain_reach`）：$`\tau`$ より下の帯から水準 $`d`$ まで下りると、$`C`$ を含む領域 $`B`$ の項目 $`(B, B, \ast, \ast, 0)`$ に marker の実行が届く（1 段は `chain_step`）。この項目の根の最上の節点は $`\rho`$ である（`topIn_congr`）。$`X'`$ では $`(c^1, Z) = l'`$ が根に届き、$`(c^1, C) = l`$ は届かないので、marker は上らず、公式は上る。するとこの項目で出力が等しく、かつ marker の出力が真に小さいので、矛盾する。

これで `HypS2` が示された（`hypS2_holds`）。頂上の定理は `omegaType_eq_weak_of_Rmk_TR`（[WyPto/Cmp/S2.lean](../WyPto/Cmp/S2.lean)、公理は propext、Classical.choice、Quot.sound だけ）になり、残る葉は `HypRmk` と `HypTRw` の 2 つである。

(R$`_{\mathrm{mk}}`$) の移植は [44-rmk-lean.md](44-rmk-lean.md) に続く。
