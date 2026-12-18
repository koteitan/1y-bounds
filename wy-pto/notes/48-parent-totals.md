# 展開後の親番号の一致を、親ごとの挿入数に帰着する

[46](46-frame-cuts.md) §2 の `HypExpandedParents` に対し、次の同値を Lean で示した。

- [RouteRuns.lean](../WyPto/Transfer/RouteRuns.lean) の `hypExpandedParents_iff_runs` は
  `HypExpandedParents ↔ HypRouteRuns`。
- [RouteTotals.lean](../WyPto/Transfer/RouteTotals.lean) の `hypExpandedParents_iff_totals` は
  `HypExpandedParents ↔ HypRouteTotals`。

どちらも [47](47-root-cases.md) の `LinkedFrames.root_cases` を使う。
根の移動についての仮定は残らない。

## 1. 同じ親が続く区間

[46](46-frame-cuts.md) §3 の共通のコピー元を S = A[j] とする。
親番号は、親がないとき 0、親の列が p のとき p+1 である。
S の先頭 i 個を写した直後の位置は、2 段のコピーの累積個数 `cut` を合成して求める。

ある番号が連続して出る最大の区間を考える。各節点の像は空でなく、
挿入分は直後の像と同じ親番号を持つ。親の列の移動は単射なので、
もとの区間の境目は出力でもちょうど親番号が変わる位置に当たる。
出力が等しければ区間の終わりはすべて一致する。逆に区間の終わりが一致すれば、
その区間内の番号は両方で等しい。最後の区間の終わりも比較に含める。

これが [RunCuts.lean](../WyPto/Transfer/RunCuts.lean) の `compose_eq_iff_runs`。
同じ親が続く途中でまで個数が等しいという [46](46-frame-cuts.md) の条件は不要になる。

## 2. 親ごとに数える

[ParentTotals.lean](../WyPto/Transfer/ParentTotals.lean) の `column_order` によると、
S の先頭の幻の節点を除き、下から上に読んだ親の列番号は広義単調減少である。
実際、上の節点から探索を始める列は、下の節点の父の列以下になる
（`parent_bound_of_candidate`）。後者は下の節点に記録された親の列以下である。

同じ番号を繰り返しても、列番号を狭義単調に移してもこの順序は変わらない。
したがって各番号の出現回数が等しければ親番号の並びも等しい。
`repeat_count` で各コピーを元の節点と挿入分に分ける。
2 通りの経路で S にもともとあった節点の寄与は一致し、両辺から消せる。
これが `compose_eq_iff_inserted` である。

## 3. 残る式

最初の差 q で、S から出る次の 2 経路を比べる。

    S -> U[j'] -> E'[q+w]
    S -> E[q]  -> 枠の規則で E[q] を写した列

S の親の列 p を t の規則で移し、さらに枠の規則で移した列を P とする。
上の経路でも同じ P になる。各段で追加した節点を、最終的な親番号が P+1 になる
ものに限って数える。1 段目の追加分も、2 段目の移動を反映してから数える。
`BalancedAt` は次の式である。

    上の経路の 1 段目の追加数 + 2 段目の追加数
      = 下の経路の 1 段目の追加数 + 2 段目の追加数

`SameInsertions` でこの式を課すのは、S に現れる親の列で `min(cr,r) <= p`
のものだけでよい。追加される番号は元の節点の番号を移したものに限られる。
また [Routes.lean](../WyPto/Transfer/Routes.lean) の `gap_from` により、
挿入には根の列以上の親が必要である。両根より左の親は移動せず、
どの段でも追加数は 0 となる。幻の節点にも追加はない。

[RouteRuns.lean](../WyPto/Transfer/RouteRuns.lean) の `commute_iff_test` は
[46](46-frame-cuts.md) §3 の場合 (A), (B) ごとにこのような同値を使う。
(B) では先の区画で決まる挿入数の関数が一意であることも使う（`FixedLeg.unique`）。

[RouteTotals.lean](../WyPto/Transfer/RouteTotals.lean) の
`official_of_weak_of_cells_totals` と `omegaType_eq_weak_of_cells_totals` は、
[44](44-rmk-lean.md) の `HypRmkCells` と、対象の最初の差で `SameInsertions` が
成り立つという `HypRouteTotals` を仮定する。この 2 条件は Lean で未証明。

## 4. 計算による確認

[確認用コード](../checks/FrameParents.lean) を
`leanman check -C . checks/FrameParents.lean` で実行する。
[46](46-frame-cuts.md) と同じ入力で、累積個数に加えて、各段の
`insertedCount` を直接計算した。比較対象外の番号では両辺が 0 であることも確認した。

| 入力 | 最初の差の件数 | 空でない接頭部 | 区間末尾 | 比較対象の親 | 追加あり |
| --- | ---: | ---: | ---: | ---: | ---: |
| small | 497 | 2350 | 1075 | 571 | 420 |
| seeds | 30 | 429 | 60 | 30 | 27 |
| boundary | 9 | 50 | 18 | 9 | 9 |
| 計 | 536 | 2829 | 1153 | 610 | 456 |

「追加あり」は 2 段を合わせた追加数が正の区間数。両辺の不一致は 0 件だった。
標準形の判定はしていない。計算結果は証明には使っていない。

[49-marker-bucket.md](49-marker-bucket.md) で印の対応を証明し、
`HypRmkCells` を行と親の列番号の比較 `HypBucketPairs` に帰着した。
