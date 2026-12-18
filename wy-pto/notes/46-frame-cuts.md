# 枠の親番号の式と、展開後の累積個数

[45-transfer-lean.md](45-transfer-lean.md) §4 の 1 式目を Lean で示した。
2 式目は最初の差の位置で 2 通りのコピーを比べる問題になる。
[FrameCuts.lean](../WyPto/Transfer/FrameCuts.lean) の
`WyPto.Chain.omegaType_eq_weak_of_cells_cuts` は、
`WyPto.Cmp.HypRmkCells` と `WyPto.Chain.HypFrameCuts` から順序型の等式を示す。
根の位置は後に [47](47-root-cases.md) で証明し、個数の条件を [48](48-parent-totals.md) で弱めた。

## 1. 枠そのもののコピー

`a = W_k`、`u = W_(k+1)`、`L = |a|-1` とし、A と U をそれぞれの山とする。
a の根を R、その列を cr、幅を `w = L-cr` とする。refs は a の最初のコピーで
選んだ参照のリスト。次の式は `cr < q <= L` の全域で成り立つ。

    parents U[q+w] = copiedParents A U R w q refs A[q]

- [Column.lean](../WyPto/Transfer/Column.lean) の `ParentScan.copyColumn_parents`。
  各 marker から次の marker の直前までを行順に並べると、marker の像、fill、
  残りの像となる。これらを下からつなげると、各節点の親番号をずらして
  `1 + gapCount` 回ずつ並べたものになる。
- [Block.lean](../WyPto/Transfer/Block.lean) の `reduced_block_parents`。
  実際に実行した各列のコピーにこの補題を適用する。
  参照の選択とそれ以前の列が同じなら、挿入数は同じである。
  これで末項を 1 下げた山同士の式が出る。
- [Suffix.lean](../WyPto/Transfer/Suffix.lean) の `link_suffix` と `gap_top`。
  末項を下げると、頂点がなくなり、残った列の各値が 1 下がり、根の真上からの
  節点列が付く。次の枠の根は元の頂点の 1 つ下を下げた節点なので、付く節点列は
  両側で同じ。その親はすべて cr より左である。頂点を戻す所では、
  参照の行が直下の節点の行を超えず、挿入数は 0 になる。
- [Link.lean](../WyPto/Transfer/Link.lean) の `link_parents`。
  共通の末尾を右から消し、頂点の親を追加する。根の列は `cr+w = L` に移る。
  [Expanded.lean](../WyPto/Transfer/Expanded.lean) の `linkedFrames_of_seq` と
  `LinkedFrames.parents_eq` で各 k に適用できる。ここまで標準形や (UD) の仮定はない。

## 2. 展開の比較

位置 y と y+w で末項を 1 増やしたものを t, t' とし、
`m = |a|-y` 回の weak 展開の山を E, E' とする。
[45-transfer-lean.md](45-transfer-lean.md) §2 の最初の差 q で残る式は

    parents E'[q+w] = copiedParents E U R w q refs E[q]

である。この式を `HypExpandedParents` としてもよい
（`omegaType_eq_weak_of_cells_expanded`）。
[Local.lean](../WyPto/Transfer/Local.lean) の `localCopy_of_bump` によると、
E[q] は A の先頭 q 列だけを使った t の 1 列のコピーで得られる。
同じく E'[q+w] は U の先頭 q+w 列を使って得られる。
どの区画についても、コピー元の位置、親番号のずれ、参照、実行結果が
`LocalCopy` に入る。`LocalCopy.unique` により結果は一意。
[Commute.lean](../WyPto/Transfer/Commute.lean) の `expandedParents_iff_commute` は、
この式が必要な位置で、A と U だけから計算する `CommuteAt` と同値なことを示す。

## 3. 2 通りのコピー

t, t' の根の列を r, r' とする。E[q] のコピー元を A[j]、E'[q+w] のコピー元を
U[j'] とする。[Routes.lean](../WyPto/Transfer/Routes.lean) で次の 2 通りを扱った。

| 根の条件 | A[j] から U[j'] を得る方法 | 補題 |
| --- | --- | --- |
| [場合 (A)](18-mkleaf.md) で `cr <= r`、`r' = r+w` | `j' = j+w` で、§1 の枠のコピー | `via_shifted` |
| [場合 (B)](19-bcase.md) で `r <= cr`、`r' = r` | `j' = q-(y-r)` で、A と U が一致する位置。そこが y 以下ならそのまま、y より右なら t の先の区画のコピー | `via_fixed` |

どちらの条件でも、元の親の列番号を一方の経路で 2 回移した結果は、
もう一方の経路で 2 回移した結果に等しい。

[Cuts.lean](../WyPto/Transfer/Cuts.lean) の `cut` は、下から i 個を写したときの
挿入分を含む節点数。挿入分はすぐ上の節点の側で数える。
連続する 2 つの cut の間では親番号が一定なので、2 回写すときは cut を合成できる。
`ParentScan.compose_eq` と `Via.compare` から、すべての i で次が一致すればよい。

1. A[j] の下から i 個を U[j'] に写し、さらに t' の規則で写した個数。
2. A[j] の下から i 個を t の規則で E[q] に写し、さらに枠の規則で写した個数。

これが `SameCuts`。隣り合う親番号が等しいと区切り方は一意とは限らないので、
この条件は十分条件としてだけ使う。

## 4. 残る仮定と確認

`HypFrameCuts` のうち、根が上のどちらかに入ることは [47](47-root-cases.md) で示した。
各場合の `SameCuts` は未証明。根が cr にあるときは r' がどこにあるかで分ける。
`hypExpandedParents_of_cuts` と `hypTRw_of_cuts` がこの条件を既存の帰着につなぐ。
別に [44-rmk-lean.md](44-rmk-lean.md) の `HypRmkCells` が残る。

[確認用コード](../checks/FrameParents.lean) は
`leanman check -C . checks/FrameParents.lean` で実行する。
両方の親番号の式、根の条件、累積個数、値の比較を調べた。
標準形の検査はしていない。計算結果は Lean の証明には使っていない。

| 入力 | (A) | (B) で j' が y 以下 | (B) で j' が y より右 | 不一致 |
| --- | ---: | ---: | ---: | ---: |
| 前ノートの 500 本、k = 0 | 485 | 12 | 0 | 0 |
| 前ノートの 10 本、k = 0, 1, 2 | 27 | 3 | 0 | 0 |
| [1,3,6,12,9], [1,3,6,12,24,9], [1,3,6,12,24,48,9]、k = 0 | 6 | 1 | 2 | 0 |

根の位置の証明は [47-root-cases.md](47-root-cases.md) に続く。
