# 辺の細分による展開の比較と共終性

[50](50-rmk-proof.md) に続き、[48](48-parent-totals.md) の
`HypExpandedParents` を証明した。同値定理から `HypRouteTotals` も従う。
Lean で結果を使うには `import WyPto.Transfer.Cofinality` とする。

## 結論

[Cofinality.lean](../WyPto/Transfer/Cofinality.lean) の定理はすべて追加仮定を持たない。
以下では `WyPto.` を省略する。

| 定理 | 内容 |
| --- | --- |
| `official_of_weak` | weak で生成できる数列は公式でも生成できる。 |
| `weakEmbedding_cofinal` | 公式のどの生成列よりも辞書式に大きい weak の生成列がある。埋め込みは数列を変えない。 |
| `b_weak_le` | 各 D について、種 [1, D+2] の weak での順位は公式での順位以下である。 |
| `omegaType_eq_weak` | `Dyn.omegaType = OmegaY.PTO.omegaType` |
| `seeds_mutually_cofinal` | 一方で種を一つ固定すると、他方でそれより順位の大きい種が取れる。両方向とも成り立つ。 |
| `omegaType_eq_woPTO` | 公式の順序型は `woPTO aca₀ OmegaY.PTO.unionTheory` に等しい。 |
| `omegaType_eq_gap` | 同じ順序型は正の k にわたる `OmegaY.PTO.Gap.Original.G k` の上限に等しい。 |

種ごとに同じ D で順位が等しいかどうかは別の問題である。

## 1. コピーを辺の置換で表す

以下のファイルは [WyPto/Transfer](../WyPto/Transfer/) にある。
[Subdivision.lean](../WyPto/Transfer/Subdivision.lean) では、列の先頭の phantom を除き、
各節点から親の番地 (p,i) と行の最小の非零指数 d を取り出す。
直前の行 s から `Row.bump s d` で得た行では、この指数はちょうど d である。

コピー F が親の列 p を移す先を `F.dest p` とする。そこで節点 i が占める区間は
`F.pos p i` から `F.last p i = F.pos p (i+1) - 1` までである。
`Map.send` は一つの辺を次のリストに置き換える。

1. d が 0 の場合だけ、区間の先頭から末尾の一つ前まで順に k を取る。
   移動先の k を親とし、指数が 0 から次の行の最小の非零指数までの辺を並べる。
2. 区間の末尾を親とする指数 d の辺を一つ付ける。

この規則を二度使うと、親の区間をさらに細分することになる。
隣り合う小区間の境目で指数が保たれるので、小区間の出力をつなぐと
合成した区間の出力になる。これが `Map.send_comp` である。
[Square.lean](../WyPto/Transfer/Square.lean) では、親の列が常に左にあることを使い、
二つの経路で各親の像の位置が一致すれば、子の辺の列と各接頭辞の長さも一致することを示す。

## 2. 実際の展開がこの規則を満たすこと

根の列を後のブロックの境界に写すと、元と同じ行が現れる位置と、
コピーが親として使う位置は異なることがある。前者が区間の先頭、後者が末尾になる。

- `Vertical`、`Landing`、`Anchor` で、境界をもう一度写しても対応する行の高さが一致する条件を示す。
  `Physical`、`Literal`、`BoundaryPath`、`Border` で根の各行についてこの条件を確認する。
- `Stage`、`Ends`、`Retained` で区間の端と実行中の参照先を対応させる。
  `Active`、`Rungs`、`Interval` で、補充される辺を順序込みで求める。
  これで `Stage.copy` が得られる。
- `Restriction` の `Block.change` により、比較する位置まで列を共有していれば、
  それ以後の列が違っていても同じ規則を使える。

## 3. 最初に違い得る列

隣り合う枠の幅の差を w、元の枠で値を 1 増やして切る位置を y とする。
二つの展開をそれぞれの枠と比較し、位置 q と q+w の直前まで一致しているとする。
[Access.lean](../WyPto/Transfer/Access.lean) の `find_run` で両方の列のコピー元を求める。
[47](47-root-cases.md) の根の二分法に応じて [Grid.lean](../WyPto/Transfer/Grid.lean) を使う。

- 根が w だけ移ると、内側のコピーの幅は等しい。コピー元も w だけずれるので、
  枠のコピーと内側のコピーをどちらから行っても辺の列が一致する。
- 根が固定されると、後の枠の内側の幅は w だけ大きくなる。位置の上限から、
  後の枠では最初のブロックに入る。そのコピー元は元の展開の一つ前のブロックにある。
  元の展開も最初のブロックなら、この一段には恒等写像を使う。

`two_routes` が両場合をまとめる。`Reading` で辺から親番号を読み、
[Agreement.lean](../WyPto/Transfer/Agreement.lean) で `HypExpandedParents` を得る。
位置 q 自身で元の枠と一致するという仮定は使わない。

## 4. 順序型への接続

展開後の親番号の一致から枠の比較が従う。[50](50-rmk-proof.md) の結果と合わせ、
`hypUDw_holds`、`hypE_holds` を経て、[Chain.lean](../WyPto/Total/Chain.lean) の
生成集合の包含と順序埋め込みを得る。公式で種 n から生成した列は、
共通の種 n+1 より小さいので埋め込みは共終である。

埋め込みから weak の順序型は公式以下となる。逆向きには独立に証明済みの
[Dyn.omegaType_le_weak](../WyPto/Total/Dynamics.lean) を使う。
順序型の等式と種の順位の上限から、二つの順位の族が互いに共終となる。
最後に WO-PTO-Lean の `omega_exact` と `positive_sup` を適用する。

主定理の `#print axioms` の結果はいずれも `propext`、`Classical.choice`、`Quot.sound` のみ。
