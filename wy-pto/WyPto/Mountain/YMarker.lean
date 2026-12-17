import WyPto.Mountain.Kappa
import WyPto.Mountain.WBand
import WyPto.Mountain.Tiling
import WyPto.Mountain.AlphaPath

/-!
# Rows of column `x₀` in a window are markers of `W(s)` (notes/41-lean.md §6, `HypCand`)

For a marker `m` of `s` (column `y`, row `C`, block-`1` reference row `κ₁`):

* `sources_eq_reduced`, `marker_current_eq`: copy data of the column `y` read the column `y` of
  `reduced`; the node of a marker is its cell there.
* `yrow_at_marker`: the copy of `m` in the block `1` is a node of row `C` of column `y + w`.
* `rowIn_Y_of_xrow`: every row of column `x₀` in `[C, κ₁]` is a row of column `y + w` of `D₁`
  ((G), `gwindow_physicalBlock`, `xrow_cand`).
* `wmarker_of_xrow`: the node of column `y + w` at such a row is a marker of `W(s)` (`alpha_gen`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem bucket_of_markerGen {f : List Nat} {l : Nat} {p : Preparation f l} {Z : Ref} {g : Nat}
    (h : MarkerGen p Z g) (hc : p.root.column < Z.column) : BucketMem p.marked Z.column Z := by
  cases h with
  | root _ hm => omega
  | step _ _ _ _ hb _ _ => exact hb

theorem sources_eq_reduced {f : List Nat} {l : Nat} {p : Preparation f l} {block : Nat}
    {start : Mountain} {refs : List Ref} {next : Nat} {before : Mountain}
    (st : DynamicBlockState p block start refs next before) {marked : Array (List Ref)}
    {refs' : List Ref} {y sh rc : Nat} (d : ColumnCopyData before marked refs' y sh rc)
    (hy : y < p.reduced.size) (hys : y < start.size) : p.reduced[y]? = some d.sources := by
  have h1 := st.base_preserved y hy
  have h2 := st.start_preserved y hys
  have := d.source_column
  rw [h2, h1] at this
  exact this

theorem marker_current_eq {marked : Array (List Ref)} {M : Mountain} {refs : List Ref}
    {y sh rc : Nat} (d : ColumnCopyData M marked refs y sh rc) {A : Mountain}
    (hA : A[y]? = some d.sources) {m : Ref} (hm : m ∈ d.bucket) {cell : Cell}
    (hcell : CellAt A m cell) : (d.marker_data m hm).current = cell := by
  obtain ⟨nodes, hn, hc⟩ := hcell
  rw [d.marker_columns m hm, hA] at hn
  obtain rfl := Option.some.inj hn
  exact Option.some.inj ((d.marker_data m hm).current_at.symm.trans hc)

/-- The copy of a marker in the block `1` has a node of the marker's row. -/
theorem yrow_at_marker {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {m : Ref} (hm : BucketMem p.marked m.column m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) :
    RowIn (p.physicalBlock hl 1) (m.column + 1 * (p.reduced.size - 1 - p.root.column))
      cell.row := by
  have hspec := p.marker_iff.mp hm
  have hy1 : p.root.column < m.column := hspec.2.1
  have hy2 : m.column < p.reduced.size := by
    obtain ⟨nodes, hn, _⟩ := hcell; exact (Array.getElem?_eq_some_iff.mp hn).1
  obtain ⟨before, d, column, st, _, hRead, _, hRun, _⟩ := block_column_cand p hl hist1 hy1 hy2
  have hmd : m ∈ d.bucket := hm
  have hsrc := sources_eq_reduced st d hy2 (by rw [p.physicalBlock_zero hl]; exact hy2)
  have hcur := marker_current_eq d hsrc hmd hcell
  obtain ⟨c, hc, hcrow⟩ := List.mem_map.mp (d.segment_bounds hmd).2.1
  have hcand : c ∈ d.candidates := List.mem_flatMap.mpr ⟨m, hmd, hc⟩
  obtain ⟨k, v, hv, hvrow, _⟩ := ColumnCopyData.copyColumn_cell_of_candidate d hRun hcand
  exact ⟨column, hRead, k, v, hv, by rw [hvrow, hcrow, hcur]⟩

/-- The boundary column `x₀` of `D₁` is the column `x₀` of `reduced`. -/
theorem x0_of_D1 {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1)) :
    (p.physicalBlock hl 1)[p.root.column + 1 * (p.reduced.size - 1 - p.root.column)]? =
      p.reduced[p.reduced.size - 1]? := by
  have hlow := st1.next_lower
  have he : p.root.column + 1 * (p.reduced.size - 1 - p.root.column) = p.reduced.size - 1 := by
    omega
  rw [he, st1.start_preserved _ (by rw [p.physicalBlock_zero hl]; omega), p.physicalBlock_zero hl]

/-- **Every row of column `x₀` in the window `[C, κ₁]` is a row of the copy of `m`.** -/
theorem rowIn_Y_of_xrow {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {m : Ref} (hm : BucketMem p.marked m.column m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ)
    {nodes : Column} (hX : p.reduced[p.reduced.size - 1]? = some nodes) {k : Nat} {xc : Cell}
    (hk : nodes[k]? = some xc) (h1 : cell.row ≤ xc.row) (h2 : xc.row ≤ κ) :
    RowIn (p.physicalBlock hl 1) (m.column + 1 * (p.reduced.size - 1 - p.root.column))
      xc.row := by
  obtain ⟨g, hgen⟩ := markerGen_of_bucket p hm
  have hG := gwindow_physicalBlock p hl 0 st1.reference_map g m hgen cell hcell κ hκ
  have hXD : (p.physicalBlock hl 1)[p.root.column + 1 * (p.reduced.size - 1 - p.root.column)]?
      = some nodes := by rw [x0_of_D1 p hl st1]; exact hX
  have hV := ColumnCopyData.column_valid_of p.reduced_valid hX
  have hrow := rowIn_of_rootRows p hl (p.reduced_root_rows hl) hm hcell
  obtain ⟨nodes', hX', ilo, clo, hilo, hclo⟩ := hrow
  rw [hX] at hX'
  obtain rfl := Option.some.inj hX'
  exact xrow_cand hXD hV.rows_strict hG (yrow_at_marker p hl hist1 hm hcell) hilo hclo k xc hk
    h1 h2

/-- **The node of the copy of `m` at a row of column `x₀` in `[C, κ₁]` is a marker of
`W(s)`.** -/
theorem wmarker_of_xrow {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') (hW : WLink p hl p')
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {m : Ref} (hm : BucketMem p.marked m.column m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ)
    {nodes : Column} (hX : p.reduced[p.reduced.size - 1]? = some nodes) {k : Nat} {xc : Cell}
    (hk : nodes[k]? = some xc) (h1 : cell.row ≤ xc.row) (h2 : xc.row ≤ κ)
    (hτ : xc.row < p.lastTop.row)
    {Ycol : Column} {a : Nat} {ya : Cell}
    (hY : (p.physicalBlock hl 1)[m.column + 1 * (p.reduced.size - 1 - p.root.column)]? =
      some Ycol)
    (hya : Ycol[a]? = some ya) (hyrow : ya.row = xc.row) :
    BucketMem p'.marked (m.column + 1 * (p.reduced.size - 1 - p.root.column))
      ⟨m.column + 1 * (p.reduced.size - 1 - p.root.column), a⟩ := by
  obtain ⟨g, hgen⟩ := markerGen_of_bucket p hm
  have hlow := st1.next_lower
  have hspec := p.marker_iff.mp hm
  have hy1 : p.root.column < m.column := hspec.2.1
  have hRt : p'.root.column = p.root.column + 1 * (p.reduced.size - 1 - p.root.column) := by
    rw [hW.root_col]; omega
  have hXD : (p.physicalBlock hl 1)[p.root.column + 1 * (p.reduced.size - 1 - p.root.column)]?
      = some nodes := by rw [x0_of_D1 p hl st1]; exact hX
  have hkη := hW.index_le_root hX hk hτ
  have hg := alpha_gen p hl p' st1 hist1 hW.reduced hRt g m hgen cell hcell κ hκ xc.row h1 h2
    nodes k xc hXD hk rfl hkη Ycol a ya hY hya hyrow
  exact bucket_of_markerGen hg (by simp only; rw [hRt]; omega)

end WyPto.Mountain

#print axioms WyPto.Mountain.bucket_of_markerGen
#print axioms WyPto.Mountain.sources_eq_reduced
#print axioms WyPto.Mountain.marker_current_eq
#print axioms WyPto.Mountain.yrow_at_marker
#print axioms WyPto.Mountain.rowIn_Y_of_xrow
#print axioms WyPto.Mountain.wmarker_of_xrow
