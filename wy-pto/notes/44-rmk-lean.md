# (R$`_{\mathrm{mk}}`$) の Lean への移植（43-m1-lean の続き）

[43-m1-lean.md](43-m1-lean.md) で `HypS2` を示したので、頂上の定理 `omegaType_eq_weak_of_Rmk_TR`（[WyPto/Cmp/S2.lean](../WyPto/Cmp/S2.lean)）の葉は `HypRmk` と `HypTRw` の 2 つである。`HypRmk` は、公式で生成される列 $`s`$ と $`m \ge 1`$ で、marker の規則の山（`mkDiagram`）が weak の山（Phyrion の `Expansion.expandDiagram`）に等しい、という主張である（12-leaves の命題 10.27）。命題 10.27 の証明は、2 つの規則の山を左から列ごとに比べる。このノートは、その列ごとの比較の枠組みを Lean に移したものである。

記号は 41-lean、43-m1-lean と同じである：$`x_0`$ は最後の列、$`c_r`$ は根の列、$`w = x_0 - c_r`$、$`\tau`$ は列 $`x_0`$ の最上の節点の行、$`s^-`$ は $`s`$ の末項を 1 減らした列。出力の列 $`X \gt x_0`$ の区画を $`i = \mathrm{blockOf}(X)`$ と書く（$`X = x + iw`$、$`c_r \lt x \le x_0`$）。

## 1. 列ごとの分解（2026-12-17 22:33、Lean で示した）

[WyPto/Cmp/Rmk.lean](../WyPto/Cmp/Rmk.lean)。

- `forIn_extract_ok`：for ループの各段が、決まった山 $`T`$ の列を順に足すなら、ループは $`T`$ の先頭部分を返す。
- `runO_ok`：山 $`T`$ の列 $`X \ge x_0`$ がどれも、$`T`$ の $`X`$ より左の部分から marker の規則（一般に判定 $`O`$ の規則）で作る列に等しければ、marker の実行は $`T`$ の長さ $`x_0 + wm`$ の先頭部分を返す。
- `WCols`、`weak_run`：weak の実行（最後の列を除く前の山 $`R`$）では、列 $`0, \ldots, x_0`$ は $`M(s^-)`$ の列である。列 $`X \gt x_0`$ は、$`R`$ の $`X`$ より左の部分から `copyColumn` で作る列である。参照（`references`）は、区画 $`i`$ の境界の列 $`c_r + iw`$ から読む。`below` は 1 列だけを読むので（`below_congr`）、区画の初めの山から読んでも $`X`$ より左の部分から読んでも同じである。1 区画分は `wcols_copyBlock`。
- 退化した場合：末項が 1 なら $`\tau = 0`$（`tau_zero_of_last_one`）。末項が 2 以上なら $`\tau \ne 0`$（`tau_ne_zero_of_last`：列 $`x_0`$ の最上の節点の値は 1、最下の節点の値は末項なので、最上の節点は最下の節点より上にある）。末項が 1 なら、どちらの規則も $`M(s)`$ の最後の列を除いた山を返す。$`s`$ が空なら、どちらも空の山を返す。
- `hypRmk_of_cols`：`HypRmk` ⇐ `HypRmkX0` ∧ `HypRmkCol`。
  - `HypRmkX0`：列 $`x_0`$（区画 0）で、marker の規則の列は $`M(s^-)`$ の列 $`x_0`$ である。
  - `HypRmkCol`：列 $`X \gt x_0`$ で、weak の実行の $`X`$ より左の部分から、marker の規則は weak の実行の列 $`X`$ を作る。これは命題 10.27 の証明の手順 1〜4（1 つの列の比較）にあたる。
- `off_block0`：公式の規則の区画 0 の列は $`M(s^-)`$ の列 $`x_0`$ である。公式の出力の山は出力の値の正準の山で（`reconstructionHolds`）、出力の値は $`s^-`$ で始まる（`expand_decrement`）。正準の山の列 $`x_0`$ は値の先頭 $`x_0 + 1`$ 項で決まる（`build_common_prefix`）。
- `hypRmkX0_of_mkOff0`：`HypRmkX0` ⇐ `HypMkOff0`。`HypMkOff0` は、区画 0 で marker の規則の列が公式の規則の列に等しい、という主張である。

頂上の定理は `omegaType_eq_weak_of_Off0_Col_TR`（公理は propext、Classical.choice、Quot.sound だけ）で、葉は次の 3 つである。

- `HypMkOff0`：区画 0 で marker の規則 = 公式の規則。
- `HypRmkCol`：列 $`X \gt x_0`$ の (R$`_{\mathrm{mk}}`$)（命題 10.27 の 1 つの列の比較）。
- `HypTRw`：$`W_k`$ の (TR⁺)（命題 10.68）。

## 2. 区画 0（2026-12-17 22:47、Lean で示した）

[WyPto/Cmp/Block0.lean](../WyPto/Cmp/Block0.lean)。`hypMkOff0_holds : HypMkOff0` は、公式で生成される列に限らず、すべての列で成り立つ。

区画 0（$`i = 0`$）では、2 つの規則が違う答えを返すような判定の呼び出しは起こらない。

- (M2)、(M3)：cutBottom の付いた項目は出てこない。場合 2 の子の cutBottom は $`i \ne 0`$ のときしか立たないからである。clean の付いた水準 2 以上の項目も出てこない。clean の子は水準 2 の項目からしか作られず、その子は水準 1 だからである。したがって場合 3、場合 4（`gens`）は呼ばれない。cleanLeft は cutBottom のない項目では 2 つの規則で同じである。
- (M1) の水準 $`d \ge 3`$：$`i = 0`$ では持ち上げ $`(h_{\mathrm{cut}} - h_\rho)\,i`$ が 0 である。また $`e = 0`$ である。そのため、場合 2 の子の列は場合 1 の子の列と同じになり、判定の値は出力に効かない（`kids0`、`childItemsO_block0`）。
- (M1) の水準 2：場合 2 の子の列は、場合 1 の子の列と $`j = h_\rho`$ の 1 項目だけが違う。場合 2 ではこの項目は clean の項目 $`(S[h_\rho], C)`$（$`C`$ は $`\rho`$ の行）で、場合 1 では plain の項目 $`S[h_\rho]`$ である。marker の規則だけが登らない場合、$`C_0 \ge 1`$ である。$`C_0 = 0`$ なら参照の行は $`C`$ 自身で、2 つの判定は同じ節点 $`(x, C)`$ から同じ探索をするからである。$`C`$ は $`S`$ の水準 2 の領域にあるので $`S[C_0] = C`$ であり（`eq_slot2`）、$`C \ne 0`$ である。したがって 2 つの項目は、どちらも節点 $`(x, C)`$ の左端の列を出す（`levelOneO_clean_plain`）。
- marker の判定は、公式の判定が成功するところでは成功する（`mkAscends_run`。`reachesRoot` は燃料 $`x + 1`$ で終わる）。

以上を水準についての帰納法でまとめたのが `runItemO_block0` で、列全体では `copyColumnO_block0` になる。

頂上の定理は `omegaType_eq_weak_of_Col_TR`（[WyPto/Cmp/Block0.lean](../WyPto/Cmp/Block0.lean)、公理は標準の 3 つだけ）で、葉は次の 2 つである。

- `HypRmkCol`：列 $`X \gt x_0`$ の (R$`_{\mathrm{mk}}`$)（命題 10.27 の 1 つの列の比較）。
- `HypTRw`：$`W_k`$ の (TR⁺)（命題 10.68）。

## 3. 数の確認

`HypMkOff0` と `off_block0`（Lean の `#eval`）：43-m1-lean の標本 85 本と、値 1〜7 の長さ 3、4、5 の列の全部（それぞれ 294、2058、14406 本で、$`\tau \ne 0`$ のもの）で、次の 3 つの列は等しかった。区画 0 の marker の規則の列、公式の規則の列、$`M(s^-)`$ の列 $`x_0`$。

判定の呼び出しごとの比較（標本 85 本、$`m = 1`$）：区画 0 では、85 本のすべてで、3 つの判定の値はどの呼び出しでも一致した。区画 1 以上（258 列）では、cleanLeft の値が違う列が 44 列、asc の値が違う列が 7 列、gens の値が違う列が 4 列あった。

`HypRmkCol`（Lean の `#eval`、2026-12-17 22:55）：weak の実行の列 $`X \gt x_0`$ ごとに、$`X`$ より左の部分から marker の規則で作った列が、weak の列 $`X`$ に等しいかを比べた（$`m = 1, 2`$）。43-m1-lean の標本 85 本で 859 列、値 1〜7 の長さ 4 の列の全部で 1185 列、長さ 5 の列の全部で 9891 列を調べ、すべて等しかった。公式で生成される列に限らない。

## 4. `HypRmkCol` の計画

2 つの規則は、どちらも最後に Phyrion の `finish`（行で並べ、値を上から決める）で列を作る。

- marker の規則（`assemble`）：出力の組 (行, 父の列 $`p`$) ごとに、節点 (行, 父 `below` $`A`$ $`q`$ 行) を作る。$`A`$ は $`X`$ より左の部分、$`q = \varphi_i(p)`$ である。最後に幻の節点を先頭に足して `finish` する。
- weak の規則（`copyColumn`）：marker ごとに、`copyEdge`（行 $`C`$ の節点）、`contour`（像）、`fill`（写し）の節点を作り、`finish` する。父は、`copyEdge` で旧い父の列が $`c_r`$ 以上なら `below` $`A`$ $`(\mathrm{col} + \mathrm{shift})`$ 行、$`c_r`$ より左なら旧い父の節点そのものである。`fill` では、父の列の行 $`p`$ の節点である。

次の順に分ける。

- (R0) 節点の並びへの帰着：weak の節点の父は、どれも「父の列の、置く行より下の最も高い節点」である。したがって、2 つの列は (行, 父の列) の組の並びで決まる（紙の証明の「行と父の列の組の集まりが同じなら、列は同じである」）。旧い父の列が $`c_r`$ より左の場合は、旧い父の節点が `below` $`A`$ (旧い父の列) (新しい行) と一致することを示す必要がある。
- (R1) marker：$`A`$ の列 $`x`$（$`x \lt x_0`$ なら $`M(s)`$ の列と同じ、$`x = x_0`$ なら $`M(s^-)`$ の列 $`x_0`$）の weak の marker と、marker の規則の $`\mathrm{Asc}(x)`$（`mkAscends`）の対応（命題 10.27 の 1、補題 10.19 (iii)。Lean の `markers_real_member_iff_parentPath`）。
- (R2) 目標：$`t_i(C)`$（`referenceAt`）と $`\kappa^{(i)}_C`$（命題 10.27 の 2。Lean の `ActualRootInterval`、Band.lean）。
- (R3) 像：`contour` の行と marker の規則の場合 2 の持ち上げ（命題 10.27 の 3。weak の側は CopyRow.lean）。
- (R4) 写し：`fill` の行と marker の規則の場合 4 の世代（命題 10.27 の 4。weak の側は FillRows.lean、GenRows.lean）。

weak の側の行の形（補題 10.20 (a)、(b)）は WyPto/Mountain/ にある。marker の規則の側、つまり項目のプログラム `runItemO mkOracles` の出力を補題 10.20 の形で書く補題は、まだ Lean に無い。これが (R1)〜(R4) の主な仕事である。

## 5. (R0) を Lean で示した（2026-12-17 22:58）

[WyPto/Cmp/RmkCells.lean](../WyPto/Cmp/RmkCells.lean)。

- `weakCells`：weak の `copyColumn` が marker ごとに集める節点の並び（`finish` に渡す前）。`copyColumn_eq_weakCells`：`copyColumn` $`=`$ `weakCells` のあと `finish`。
- `cellOfEmit`：`assemble` が出力の組 (行, 父の列) 1 つから作る節点。`assemble_eq_finish`：出力の行が増えるなら、`assemble` $`=`$ `cellOfEmit` を並べたものの先頭に幻の節点を足して `finish`。
- `finish_rows_nodup`：`finish` が成功すれば、入力の節点の行は重ならない（`validateColumnRows` の隣り合う行の検査と、整列から）。
- `HypRmkCells`：列 $`X \gt x_0`$ で、weak の集めた節点の並びは、marker の規則の節点の並びの先頭に幻の節点を足したものの並べ替えであり、marker の規則の出力の行は増える。
- `hypRmkCol_of_cells`：`HypRmkCol` ⇐ `HypRmkCells`（`Mountain.finish_congr`：行が重ならなければ、`finish` は入力の並べ替えで変わらない）。

頂上の定理は `omegaType_eq_weak_of_Cells_TR`（公理は標準の 3 つだけ）で、葉は `HypRmkCells` と `HypTRw` である。`HypRmkCells` は紙の証明の「行と父の列の組の集まりが同じ」の部分で、(R1)〜(R4) はこの節点の比較になる。

[49-marker-bucket.md](49-marker-bucket.md) で印の対応を証明し、
`HypRmkCells` を行と親の列番号の比較 `HypBucketPairs` に帰着した。
