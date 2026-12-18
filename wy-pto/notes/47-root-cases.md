# 値を 1 増やした位置での根の移動

[46-frame-cuts.md](46-frame-cuts.md) §3 で使う根の条件をすべて Lean で示した。
隣り合う枠を a, u とし、a の根の列を cr、最後の列を L、幅を w = L-cr とする。
cr < y < L で、a の列 y までを取り、末項を 1 増やした列の準備を t とする。
u の列 y+w で同じ操作をした準備を t' とする。根の列をそれぞれ r, r' と書く。

a の末項を 1 減らした山の列 y を下から見る。値 v の節点から閾値 v+1 で
父を探し、値 v の節点に着くとき「等号が出る」と呼ぶ。
最初に等号が出る出発点を s、その高さを h、a の元の最上段を τ とする。
着地点は t の根。下から数えたその番号を i、a の根の番号を I とする。

| 条件 | 結論 | Lean |
| --- | --- | --- |
| cr < r | r' = r+w | [LinkedFrames.root_shifted](../WyPto/Transfer/RootShift.lean) |
| r < cr | r' = r | [LinkedFrames.root_fixed](../WyPto/Transfer/RootCases.lean) |
| r = cr, i < I | r' = cr | [LinkedFrames.root_fixed_lower](../WyPto/Transfer/LowerRoot.lean) |
| r = cr, I <= i | r' = cr または r' = cr+w | [LinkedFrames.root_at_or_left](../WyPto/Transfer/RootCases.lean) |

[LinkedFrames.root_cases](../WyPto/Transfer/RootCases.lean) は
`(cr <= r かつ r' = r+w) または (r <= cr かつ r' = r)` を示す。
最初の差 q を仮定せず、すべての内点 y で成り立つ。h に上限はない。

## 証明

1. [FirstTie.lean](../WyPto/Transfer/FirstTie.lean) の `firstTie_bump` は、
   等号の着地列が r で、t の最上段が h と着地した行に B を適用した結果であることを示す。
   列 y までの一致だけでよい。`LinkedFrames.bump_ties` で a と u を同じコピー操作の
   前後の山に移し、`FirstTie.unique` で着地列を比較する。
2. [MarkerRoot.lean](../WyPto/Transfer/MarkerRoot.lean) で、s が marker なら
   r は cr より右で、元の高さのコピーで最初の等号が出ることを示した。
   marker 以外では [EffectiveTie.lean](../WyPto/Transfer/EffectiveTie.lean) の
   `effective_firstTie` を使う。下側に挿入された節点と、元からあった節点の像を分けて調べる。
3. [TieBound.lean](../WyPto/Transfer/TieBound.lean) の `parent_bound_of_candidate` により、
   s より下の実節点の父の列はすべて r 以上である。したがって cr <= r なら
   高さによらず、それらの像で等号が出ない。cr < r のとき s の等号の着地列は
   r+w になる。値が 1 のときは父がないため、
   [TopTie.lean](../WyPto/Transfer/TopTie.lean) で閾値 2 の探索経路全体を写した。
4. r < cr のとき、[FixedTie.lean](../WyPto/Transfer/FixedTie.lean) の
   `fixed_tie_path` で元の等号の着地点までの父の経路を取る。
   [TopFixed.lean](../WyPto/Transfer/TopFixed.lean) の `path_into_left` により、
   根の列を飛び越える場合も、そこを通る場合も、コピーから元の着地点まで経路がつながる。
   高い行で根の列から左へ出る辺は、境界の節点の値と父の対応から得る。
   先に等号が出ないことには `noeq_unmarked_copy` を使う。
5. r = cr かつ i < I なら、[LowerRoot.lean](../WyPto/Transfer/LowerRoot.lean)
   により元の着地点で等号が出る。I <= i なら、コピーの高さで山を切り、
   列 L のその高さ以下の最上の節点 b まで経路を写す。
   高さが τ 以上なら `blocks_root_value_at_frontiers` により b の値は元の着地点の値に等しい。
6. τ より低いときは i = I となる。[BoundaryCut.lean](../WyPto/Transfer/BoundaryCut.lean)
   の `root_front_low` で、元の列 L の上から 2 番目の行を基準に分ける。
   その行より下なら、元の父への辺を切った高さに射影し、末項を 1 減らした山へ移すと、
   b から元の着地点までの経路が得られる。その行以上なら b 自身が元の着地点と同じ値を持つ。
   [RootLanding.lean](../WyPto/Transfer/RootLanding.lean) の `lands_root` は、
   経路なら cr、値が等しければ L = cr+w で等号が出ることを示す。

## 順序型の等式に残る条件

[RootCases.lean](../WyPto/Transfer/RootCases.lean) の `hypFrameCuts_of_counts` が
`HypRouteCounts` から `HypFrameCuts` を導く。したがって `omegaType_eq_weak_of_cells_counts`
の仮定は [44](44-rmk-lean.md) の `HypRmkCells` と [46](46-frame-cuts.md) §3 の
両場合での累積個数の一致 `HypRouteCounts` の 2 つである。
後者は [48](48-parent-totals.md) の親ごとの挿入数の一致まで弱められる。

## 計算による確認

[確認用コード](../checks/FrameParents.lean) で a, u の両方について、列の下から
等号を探し、準備で得た根と列番号・節点番号が一致することを調べた。
前ノートと同じ入力を使い、最初の差での 536 件を分類した。
r = cr の 2 欄は観測した r' で分けた。標準形の判定はしていない。

| 入力 | cr < r | r < cr, h < τ | r < cr, τ <= h | r = cr, r' = cr+w | r = cr, r' = cr |
| --- | ---: | ---: | ---: | ---: | ---: |
| small | 116 | 0 | 12 | 369 | 0 |
| seeds | 3 | 2 | 0 | 24 | 1 |
| boundary | 6 | 0 | 3 | 0 | 0 |

計算結果は証明には使っていない。
