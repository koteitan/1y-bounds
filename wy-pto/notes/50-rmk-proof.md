# weak の展開と marker 規則の一致

[49](49-marker-bucket.md) の `HypBucketPairs` を Lean で証明した。
[Plain.lean](../WyPto/Transfer/Plain.lean) の `WyPto.Cmp.hypRmkCells_holds`、
`WyPto.Cmp.hypRmk_holds` と `WyPto.Chain.hyp66_holds` には追加の仮定がない。
これで official から生成した入力では、同じ項番号の weak 展開は辞書式順序で
official 展開以下になる。生成集合の包含にはさらに、途中の接頭辞からの展開の比較が必要になる。

## 列の比較

以下のファイルはすべて [WyPto/Transfer](../WyPto/Transfer/) にある。

1. `High` と `LowerPairs` で、切断行以上の部分を分離する。
   末尾の列では、切断行に向かう隙間の補充を下側に含める。
   `Leaf`、`Partition`、`Slots`、`LocalLabels` により、残りの行と親番号の
   リストの一致は、子の範囲と葉の親番号の確認から従う。両リストの順序もここで使う。
2. `Boundary`、`MarkerTotal` で下側の実行が成功することを示す。
   `ActualColumn`、`LeafCases` では、切断に関係しない葉や最下段で親を省略した場合を扱う。
3. `Recorded` で、印の行 C と参照行 K の間 C < S <= K にある候補を、
   その生成に必要な世代数で特徴づける。
   `WindowCost` から `CleanSlots` までで、親の位置に応じた世代数の差を求め、
   最初の持ち上げ以降の子の範囲と葉の親番号を示す。
4. `Entry`、`FreshBand`、`CapTop` で最初の持ち上げの条件を整理する。
   `LastMarker`、`BandLift`、`BlockHeight` で区画について帰納し、
   各区画での高さの増分を求める。`LowSource`、`FreshHeight` でこれを実際の列に適用する。
5. `Movement`、`Images`、`ImageLabels` で、下側の節点は元の節点の像か、
   印から参照行までの補充のどちらかであることを親番号込みで示す。
   `MotionTop`、`Aligned`、`Shifted`、`Track` で、最初の持ち上げに至るまでの
   項目を追跡する。`Plain` がこの結果と 3、4 を合わせて列の比較を終える。

## 順序型への接続

`WyPto.Chain.official_of_weak_of_totals` は weak の生成集合から official の
生成集合への包含を、`WyPto.Chain.omegaType_eq_weak_of_totals` は順序型の等式を示す。
両方の前提は [48](48-parent-totals.md) の `HypRouteTotals` 一つである。
[51](51-subdivision.md) でこの前提を証明し、順序型の等式と共終性を得た。
