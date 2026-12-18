# 枠の間の比較を親の列番号に帰着する

[17-ud.md](17-ud.md) の命題 10.68 の Lean 化を進めた。
[WyPto/Transfer/Frames.lean](../WyPto/Transfer/Frames.lean) の
`WyPto.Chain.official_of_weak_of_cells_parents` は、次の 2 条件のもとで、
weak で生成されるすべての数列が公式でも生成されることを示す。
同じ条件から `omegaType_eq_weak_of_cells_parents` が順序型の等式を示す。

- `WyPto.Cmp.HypRmkCells` は、weak の展開と marker の規則の節点の一致。
  [44-rmk-lean.md](44-rmk-lean.md) から引き続き未証明。
- `WyPto.Chain.HypFrameParents` は、以下の一対の位置で親の列番号の並びを対応させる条件。
  この条件自体は未証明。`hypTRw_of_parents` で、これから `HypTRw` が出る。

## 1. 展開回数を固定する

[Bound.lean](../WyPto/Transfer/Bound.lean) の `udat_iff_bounded`。
`1 <= y < |a|-1` とし、`a↑y` を位置 y まで取り、最後の値を 1 増やした列とする。
`UDat a y` は次と同値である。

    a <= (a↑y)[|a|-y]_weak

実際、`a↑y` の末項は 2 以上で、正の回数 m で展開すると長さは少なくとも
`y+m` である。展開回数を増やすと末尾に項が付く。長さがすでに `|a|` 以上のとき、
a より小さければ、項を足しても小さいままである。

## 2. 同じ回数で 2 組を比べる

`a = W_k`、`u = W_(k+1)`、`L = |a|-1`、幅を w とする。
`hypSSgen_holds` は既存の等号の補題をつないで (SS) を取り出したもので、
`frame_length` から `|u| = |a|+w`。根の列は `cr = L-w`。
`cr < y < L` について次の 2 組を比べる。

    m = |a|-y = |u|-(y+w)
    a    と    e  = (a↑y)[m]_weak
    u    と    e' = (u↑(y+w))[m]_weak

`a <= e` を仮定する。u が e' の先頭部分なら終わりである。
そうでなければ、`a[q] != e[q]` または `u[q+w] != e'[q+w]` となる最初の q を考える。
展開の先頭部分は位置 y、y+w まで保存されるので `y < q`。どちらの展開も十分長い。

[Compare.lean](../WyPto/Transfer/Compare.lean) の `CopyAtDifference.transfer` は、
`e' < u` と仮定して q を進める。両方の組でそれより前の値が一致していれば、
`a[q] <= e[q]` かつ `e'[q+w] <= u[q+w]` である。§3 の条件があれば、両方とも
等号になる。最後まで一致すると u が e' の先頭部分になり矛盾する。
この帰納法は `a = e` の場合も扱う。

## 3. 列を親番号で比べる

[ColumnMono.lean](../WyPto/Cmp/ColumnMono.lean) の `build_parentLt` で、
同じ先頭部分の後に異なる値を付けて正準に組み立てた列を比べた。
下から (行, 左参照) が初めて異なるところで、値の小さい側はそこで終わるか、
親の列番号が真に小さい。これは行も違う場合に成り立つ。
[Parents.lean](../WyPto/Transfer/Parents.lean) の `build_parents_iff` により、
親の列番号だけの辞書式順序と値の順序が同値になる。
`parents` は親なしを 0、親が列 p にある場合を p+1 と符号化する。

`CommonCopy` は q の 2 列をそれぞれ q+w の 2 列に写すとき、次の規則で
親番号の並びが得られるという条件である。

1. `p < cr` の親はそのまま、`cr <= p` の親は p+w に移す。
2. 各番号を 1 回以上繰り返す。追加回数はその節点までの (行, 左参照) の並びの
   関数で、2 列で共通の関数を使う。

[10-kk.md](10-kk.md) の補題 10.15 と系 10.16 では、節点の像の直後のすき間を扱う。
ここでは、そのすき間を次の節点の像と一緒に数える。両者は同じ親番号を持つからである。
最初に親番号が違う節点では、繰り返しの最初の 1 個で大小が決まる。
それより前では繰り返し回数も同じである（`ParentLt.repeat_lt`）。

## 4. weak の挿入数を使う具体的な方法

[Gaps.lean](../WyPto/Transfer/Gaps.lean) の `copyAtDifference_of_gaps` を使うと、
`HypFrameParents` に必要な `CopyAtDifference` は次の 2 式から出る。
A, E, U, E' は a, e, u, e' の正準の山である。r は A の根、refs は A の境界の行から
U の列 L で `below` により選んだ参照を使う。

    parents U[q+w]  = copiedParents A U r w q refs A[q]
    parents E'[q+w] = copiedParents E U r w q refs E[q]

- `markerVia_iff` は、すぐ下の節点が marker であるかを、今の節点の左参照と
  すぐ下の行から判定する。最初の 1 歩の後は列 q より左にしか行かない。
  `gapCount_congr` により A と E で同じ関数が使える。
- `gapCount_nonmarker` と `gapCount_segment` は、非 marker の追加回数が 0 で、
  marker の追加回数が実際の `fill` の長さに等しいことと、その全節点の親番号を示す。

**続き**。[46-frame-cuts.md](46-frame-cuts.md) で 1 式目を末尾の列まで示した。
2 式目については、根の位置と累積個数の条件 `HypFrameCuts` から示した。
この条件は未証明である。

## 5. 計算による確認

`wy-pto` で `leanman check -C . checks/FrameParents.lean` を実行する。
[確認用コード](../checks/FrameParents.lean) は上の 2 式と `u <= e'` を調べる。
標準形であることは検査していない。一般の証明には使っていない。

| 入力 | 調べた枠 k | 比較数 | 挿入あり | 不一致 |
| --- | --- | ---: | ---: | ---: |
| [1,a,b,c,d] で a,b,c は 1〜5、d は 2〜5 の 500 本 | 0 | 497 | 199 | 0 |
| コード中の 10 本 | 0, 1, 2 | 30 | 30 | 0 |
