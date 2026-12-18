# weak の印を使った marker 規則の実行

[44](44-rmk-lean.md) の (R0) を進め、(R1) の印の対応を実際のプログラムで示した。
[BucketRun.lean](../WyPto/Transfer/BucketRun.lean) の
`WyPto.Chain.omegaType_eq_weak_of_bucket_totals` は次の 2 条件から順序型の等式を示す。

- `HypBucketPairs` は、weak の印を直接使った項目のプログラムが、weak の展開で
  実際にできた列と同じ行と親の列番号を順に出すこと。
- `HypRouteTotals` は、[48](48-parent-totals.md) の親ごとの挿入数の一致。

その後、[50](50-rmk-proof.md) で前者を証明した。同じ仮定の下で `official_of_weak_of_bucket_totals` が
weak で生成されるすべての列が official でも生成されることを示す。

## 1. 途中までの実行と完成した山

入力を `f ++ [l]`、`l > 1`、末尾の位置を `x0 = |f|`、根の列を cr とする。
`HypRmkCells` の R は weak の途中までの実行で、長さは区画の切れ目に限らない。
[WeakPrefix.lean](../WyPto/Transfer/WeakPrefix.lean) の `WCols.prefix` は、
コピーに使う先行列が同じなら次の列も同じであることを帰納的に使う。
`WCols.realise` で区画を R の長さより 1 つ多く取り、最後の列を取り除いても
R 全体が残るようにした。weak の再構成定理から、R のすべての列で正準な山の補題が使える。

[Local.lean](../WyPto/Transfer/Local.lean) の `localCopy_with_data` は、
各列 X > x0 のコピーの直前の山と、実際の `ColumnCopyData` を取り出す。
[WeakCandidates.lean](../WyPto/Transfer/WeakCandidates.lean) の `weakCells_perm` により、
完成した列の値だけをすべて 0 に戻すと、並べ替えを除いて `weakCells` と同じになる。

## 2. 行と親の列番号から節点を復元する

[EmitPairs.lean](../WyPto/Transfer/EmitPairs.lean) の `Matches` は、
出力する組のリスト es と weak の列 c に対する 2 つの式である。

    0 :: es.map (fun e => stored e.row) = c.toList.map Cell.row
    0 :: es.map (emitCode ctx)          = parents c

先頭の 0 は幻の節点である。親が明示されるときは、
コピーの規則で移した親の列番号に 1 を足す。
公式の行 0 で親が省略されるときは直前の列の幻の節点を指すので、番号は X になる。
ほかの行で親が省略されると番号は 0 になり、実節点の番号とは一致しない。

`Matches.cells` はこの 2 式から、出力が空でないこと、行の狭義単調性、
各節点の親の列内の番号まで含めた一致を導く。とくに親が cr より左にあり
weak が古い参照を保つときも、正準な山の `below_eq_left` が使える。
[MarkerPairs.lean](../WyPto/Transfer/MarkerPairs.lean) の `hypRmkCells_of_pairs` が
これを [44](44-rmk-lean.md) の結果につなぐ。

## 3. 印の対応

[12](12-leaves.md) 命題 10.27 の 1 にあたる。
marker の規則は元の山を読み、weak は末項を 1 減らした山を読む。

1. [MarkerPath.lean](../WyPto/Transfer/MarkerPath.lean) で同じ行の親を 1 歩たどる操作を比べた。
   x < x0 なら列全体が一致する。x = x0 でもすぐ上の節点が旧頂点より低ければ、
   今の節点の行と上の節点の左参照が保たれる。この条件を `StableEdge` とした。
   2 歩目からは x0 より左の列しか読まない。
2. [MarkerOracles.lean](../WyPto/Transfer/MarkerOracles.lean) では、元の山で根の列へ届く経路を
   参照行へ射影した。これで `mkAscends` の最初の判定 `ascends` が成功する。
   次の判定は、根の節点以下の行では weak の印の有無と同値である。
3. [ReachedMarker.lean](../WyPto/Transfer/ReachedMarker.lean) の `reached_stable` で
   実際の判定から `StableEdge` の仮定を外した。最後の列で辺が変わり得るのは、
   判定する行 C が根の行と一致し、旧頂点がその直後の行になる場合だけ。
   水準 2 以上の領域は C とその直後の行をともに含む。しかし到達した領域は
   旧頂点より下にあるため、この場合は起きない。
4. [MarkerBucket.lean](../WyPto/Transfer/MarkerBucket.lean) の `MarkerContext.asc` は、
   行 C に節点がない場合も含め、判定結果を印の表から求める。
   `MarkerContext.clean` は、写しの元として受け継ぐ行が必ず実在して印を持つことを示す。
   したがって写しの親と世代数も、末項を減らした山の親の鎖から読める。
5. [BucketRun.lean](../WyPto/Transfer/BucketRun.lean) の `MarkerContext.emits` で
   これら 3 つの置き換えを列全体に適用した。成功と失敗を含む実行結果の等式である。
   `hypRmkPairs_iff_bucket` により `HypRmkPairs ↔ HypBucketPairs` となる。

## 4. 写しの行と親の世代数

[MarkerWindow.lean](../WyPto/Transfer/MarkerWindow.lean) の `MarkerContext.clean_windows` は、
写しの元の行 C に対するプログラムの世代数が g+1 のとき、weak の実際の区画で
コピー先が世代 g+1、移動後の親の列が世代 g の `GWindow` を満たすことを示す。
両列は同じ `ActualRootInterval` の目標行を使う。

C から目標行までで、境界列の隣り合う行を a, b とする。a <= y < b で
親の列の y 以下の最大の行を z とすると、`MarkerContext.clean_floor` により

    exc z y = exc a y - g
    コピー先に行 y がある  <->  exc z y <= 1

となる。引き算は 0 で止める。`exc` は行の差のカントール標準形の係数和である。
ここで「コピー先」は末尾を取り除く前の weak の区画を指す。
項目の再帰がこの範囲の行を順に出すことや、範囲外の像とのつながりはまだ示していない。

## 5. 計算による確認

`leanman check -C . checks/MarkerPairs.lean` で[検査](../checks/MarkerPairs.lean)を実行する。
区画数は 3。印の表を使う前後の出力リストを比べ、さらに上の 2 式を検査した。

| 入力 | 本数 | X > x0 の列 | うち x = x0 | 実節点 | 最下段の親省略 |
| --- | ---: | ---: | ---: | ---: | ---: |
| small | 500 | 2638 | 1000 | 11615 | 1630 |
| seeds | 10 | 56 | 20 | 1079 | 22 |
| extra | 4 | 53 | 8 | 386 | 53 |
| 計 | 514 | 2747 | 1028 | 13080 | 1705 |

不一致は 0 件。標準形の検査はしていない。計算結果は証明には使っていない。
