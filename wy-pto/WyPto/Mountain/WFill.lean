import WyPto.Mountain.YMarker
import WyPto.Mountain.CopyTwoLeg

/-!
# The parent column of a fill of `W(s)` (notes/41-lean.md §6, `HypCand`, left references)

Let `m` be a marker of `s` (column `y`, row `C`, block-`1` reference row `κ₁`) with weak parent
`q` (`marker_weak_parent`). For every row `η` of column `x₀` in `[C, κ₁]`, the copy of `q` in the
block `1` has a node of row `η` (`q_copy_row`), so by `copy_twoLeg` the node above the node of
row `η` of the copy `Y = y + w` of `m` has its left reference in column `col q + w`
(`upper_left_col`). Hence every marker of `W(s)` in column `Y` with row in `[C, κ₁]` fills over
the column `col q + w` shifted by the block of `W(s)` (`wfill_parent`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- **A marker has a weak parent, at or right of the root column.** -/
theorem marker_weak_parent {f : List Nat} {l : Nat} (p : Preparation f l) {m : Ref}
    (hm : BucketMem p.marked m.column m) :
    ∃ q g, weakParent p.reduced m = .ok (some q) ∧ MarkerGen p q g ∧
      p.root.column ≤ q.column := by
  obtain ⟨g, hg⟩ := markerGen_of_bucket p hm
  have hspec := p.marker_iff.mp hm
  cases hg with
  | root _ hc => have := hspec.2.1; omega
  | step _ q g' _ _ hweak hq => exact ⟨q, g', hweak, hq, MarkerGen.root_le hq⟩

/-- **The copy of the weak parent has every row of column `x₀` in the window.** -/
theorem q_copy_row {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {m : Ref} {cell : Cell} (hcell : CellAt p.reduced m cell) {q : Ref} {g : Nat}
    (hweak : weakParent p.reduced m = .ok (some q)) (hq : MarkerGen p q g) {κ : Row}
    (hκ : referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ)
    {nodes : Column} (hX : p.reduced[p.reduced.size - 1]? = some nodes) {k : Nat} {xc : Cell}
    (hk : nodes[k]? = some xc) (h1 : cell.row ≤ xc.row) (h2 : xc.row ≤ κ) :
    RowIn (p.physicalBlock hl 1) (q.column + 1 * (p.reduced.size - 1 - p.root.column))
      xc.row := by
  obtain ⟨col0, c0, up0, qc, hcol0, hc0, _, _, _, hqcell, hqrow⟩ :=
    weakParent_iff_twoLeg.mp hweak
  have hcm : c0 = cell := by
    obtain ⟨n1, h1', h2'⟩ := hcell
    rw [hcol0] at h1'
    obtain rfl := Option.some.inj h1'
    exact Option.some.inj (hc0.symm.trans h2')
  subst hcm
  cases hq with
  | root _ hqc =>
    have hXD := x0_of_D1 p hl st1
    rw [hqc]
    exact ⟨nodes, by rw [hXD]; exact hX, k, xc, hk, rfl⟩
  | step _ q' g' hlt hb _ _ =>
    have hκ' : referenceAt (p.physicalBlock hl 1) refs1 qc.row = .ok κ := by rw [hqrow]; exact hκ
    exact rowIn_Y_of_xrow p hl st1 hist1 hb hqcell hκ' hX hk (by rw [hqrow]; exact h1) h2

/-- **The node above a window row of the copy of `m` has its left reference in column
`col q + w`.** -/
theorem upper_left_col {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {m : Ref} (hm : BucketMem p.marked m.column m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {q : Ref} {g : Nat}
    (hweak : weakParent p.reduced m = .ok (some q)) (hq : MarkerGen p q g)
    (hqc : p.root.column ≤ q.column) {κ : Row}
    (hκ : referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ)
    {nodes : Column} (hX : p.reduced[p.reduced.size - 1]? = some nodes) {k : Nat} {xc : Cell}
    (hk : nodes[k]? = some xc) (h1 : cell.row ≤ xc.row) (h2 : xc.row ≤ κ)
    {Ycol : Column} {a : Nat} {ya upper : Cell}
    (hY : (p.physicalBlock hl 1)[m.column + 1 * (p.reduced.size - 1 - p.root.column)]? =
      some Ycol)
    (hya : Ycol[a]? = some ya) (hyrow : ya.row = xc.row) (hup : Ycol[a + 1]? = some upper) :
    ∃ b, upper.left = some ⟨q.column + 1 * (p.reduced.size - 1 - p.root.column), b⟩ := by
  have hspec := p.marker_iff.mp hm
  have hmn : m.column < p.reduced.size := by
    obtain ⟨n1, h1', _⟩ := hcell; exact (Array.getElem?_eq_some_iff.mp h1').1
  obtain ⟨Pcol, hP, b, pb, hpb, hpbrow⟩ :=
    q_copy_row p hl st1 hist1 hcell hweak hq hκ hX hk h1 h2
  have htl := copy_twoLeg p hl st1 hist1 hspec.2.1 hmn hm hweak hqc hcell hκ
    (by rw [← hyrow] at h1; exact h1) (by rw [← hyrow] at h2; exact h2) hY hya rfl hP hpb
    (by rw [hpbrow, hyrow])
  obtain ⟨col', c', up', pc', hcol', _, hup', hul', _, _, _⟩ := htl
  simp only at hcol' hup'
  rw [hY] at hcol'
  obtain rfl := Option.some.inj hcol'
  rw [hup] at hup'
  obtain rfl := Option.some.inj hup'
  exact ⟨b, hul'⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.marker_weak_parent
#print axioms WyPto.Mountain.q_copy_row
#print axioms WyPto.Mountain.upper_left_col
