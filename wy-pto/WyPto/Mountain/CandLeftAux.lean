import WyPto.Mountain.YCases
import WyPto.Mountain.WBand
import WyPto.Mountain.Compose

/-!
# Auxiliary facts for `HypCandLeft` (notes/41-lean.md §6)

* `kappa1_of_marker`: every marker of `s` has a block-`1` reference row `κ₁ ≥ C`.
* `kappa1_lt_marker`: `κ₁(m) < C_{m'}` for a higher marker `m'`.
* `wmarker_at_row`: a row `η` of column `x₀` with `C ≤ η ≤ κ₁(m)` carries a marker of `W(s)` in
  column `Y = y + w`.
* `wmarker_row_x0`: the row of a marker of `W(s)` is a row of column `x₀`.
* `sourceParent_eq_weak`: the source parent of a marker is its weak parent.
* `lift_inj`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem kappa1_of_marker {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {y : Nat} {m : Ref} (hm : BucketMem p.marked y m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) :
    ∃ κ, referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ ∧ cell.row ≤ κ := by
  have hspec := p.marker_iff.mp hm
  have hy1 : p.root.column < y := by rw [← hspec.1]; exact hspec.2.1
  have hy2 : y < p.reduced.size := by
    obtain ⟨n1, h1, _⟩ := hcell; rw [hspec.1] at h1; exact (Array.getElem?_eq_some_iff.mp h1).1
  obtain ⟨before, d, column, st, _, _, _, _, _⟩ := block_column_cand p hl hist1 hy1 hy2
  have hsrc := sources_eq_reduced st d hy2 (by rw [p.physicalBlock_zero hl]; exact hy2)
  have hmd : m ∈ d.bucket := hm
  have hm' : BucketMem p.marked m.column m := by rw [hspec.1]; exact hm
  have hcur := marker_current_eq d hsrc hmd hcell
  refine ⟨(d.marker_data m hmd).targetCell.row, ?_, ?_⟩
  · have h1 := (d.marker_data m hmd).reference
    rw [st.referenceAt_preserved, hcur] at h1
    rw [st1.referenceAt_preserved]
    exact h1
  · have := (d.marker_data m hmd).target_lower
    rw [hcur] at this; exact this

theorem kappa1_lt_marker {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {y : Nat} {m m' : Ref} (hm : BucketMem p.marked y m) (hm' : BucketMem p.marked y m')
    (hlt : m.index < m'.index) {cell cell' : Cell}
    (hcell : CellAt p.reduced m cell) (hcell' : CellAt p.reduced m' cell') {κ : Row}
    (hκ : referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ) : κ < cell'.row := by
  have hspec := p.marker_iff.mp hm
  have hy1 : p.root.column < y := by rw [← hspec.1]; exact hspec.2.1
  have hy2 : y < p.reduced.size := by
    obtain ⟨n1, h1, _⟩ := hcell; rw [hspec.1] at h1; exact (Array.getElem?_eq_some_iff.mp h1).1
  obtain ⟨before, d, column, st, _, _, _, _, _⟩ := block_column_cand p hl hist1 hy1 hy2
  have hsrc := sources_eq_reduced st d hy2 (by rw [p.physicalBlock_zero hl]; exact hy2)
  have hmd : m ∈ d.bucket := hm
  have hmd' : m' ∈ d.bucket := hm'
  have hcol' : m'.column = y := d.marker_columns m' hmd'
  have hcur := marker_current_eq d hsrc hmd hcell
  have hcur' := marker_current_eq d hsrc hmd' hcell'
  have htl := ColumnCopyData.target_lt_higher d hmd hmd' hlt
  have h1 := (d.marker_data m hmd).reference
  rw [st.referenceAt_preserved, hcur] at h1
  rw [st1.referenceAt_preserved, h1] at hκ
  rw [← Except.ok.inj hκ, ← hcur']
  exact htl

/-- **A row of column `x₀` in the window of `m` carries a marker of `W(s)` in column `Y`.** -/
theorem wmarker_at_row {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') (hW : WLink p hl p')
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {m : Ref} (hm : BucketMem p.marked m.column m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ) {η : Row}
    (hη : RowIn p.reduced (p.reduced.size - 1) η) (h1 : cell.row ≤ η) (h2 : η ≤ κ)
    (hτ : η < p.lastTop.row) :
    ∃ Ycol a ya,
      (p.physicalBlock hl 1)[m.column + 1 * (p.reduced.size - 1 - p.root.column)]? = some Ycol ∧
      Ycol[a]? = some ya ∧ ya.row = η ∧
      BucketMem p'.marked (m.column + 1 * (p.reduced.size - 1 - p.root.column))
        ⟨m.column + 1 * (p.reduced.size - 1 - p.root.column), a⟩ := by
  obtain ⟨nodes, hX, k, xc, hk, hxc⟩ := hη
  subst hxc
  obtain ⟨Ycol, hY, a, ya, hya, hyarow⟩ := rowIn_Y_of_xrow p hl st1 hist1 hm hcell hκ hX hk h1 h2
  exact ⟨Ycol, a, ya, hY, hya, hyarow,
    wmarker_of_xrow p hl p' hW st1 hist1 hm hcell hκ hX hk h1 h2 hτ hY hya hyarow⟩

/-- **The row of a marker of `W(s)` is a row of column `x₀`.** -/
theorem wmarker_row_x0 {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') (hW : WLink p hl p')
    {Z : Ref} (hZ : BucketMem p'.marked Z.column Z) {zc : Cell}
    (hzc : CellAt (p.physicalBlock hl 1) Z zc) :
    RowIn p.reduced (p.reduced.size - 1) zc.row := by
  have hspec := p'.marker_iff.mp hZ
  obtain ⟨_, _, _, ri, hri, path⟩ := hspec
  obtain ⟨nodes, hn, hrc⟩ := hW.rootCell_at
  have hlt := (Array.getElem?_eq_some_iff.mp hrc).1
  have hri' : ri < nodes.size := by omega
  obtain ⟨rc, hrc'⟩ : ∃ rc, nodes[ri]? = some rc := ⟨nodes[ri], Array.getElem?_eq_getElem hri'⟩
  have hroot : CellAt p'.reduced ⟨p'.root.column, ri⟩ rc := by
    refine ⟨nodes, ?_, hrc'⟩
    simp only
    rw [hW.reduced, hW.root_col]
    obtain ⟨_, _, _, state, _⟩ := p.physicalBlock_step_history hl 0
    rw [state.base_ambient _ p.reduced_last_exists]
    exact hn
  have hcur : CellAt p'.reduced Z zc := by rw [hW.reduced]; exact hzc
  have := ForwardWeakPath.row_eq path hroot hcur
  exact ⟨nodes, hn, ri, rc, hrc', this.symm⟩

/-- **The source parent of a marker is its weak parent.** -/
theorem sourceParent_eq_weak {mountain : Mountain} {marked : Array (List Ref)}
    {references : List Ref} {sourceColumn shift rootColumn : Nat}
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {A : Mountain} (hA : A[sourceColumn]? = some d.sources) {m : Ref} (hm : m ∈ d.bucket)
    {q : Ref} (hweak : weakParent A m = .ok (some q)) :
    (d.marker_data m hm).sourceParent = q := by
  obtain ⟨col0, c0, up0, qc, hcol0, _, hup0, hul0, _, _, _⟩ := weakParent_iff_twoLeg.mp hweak
  rw [d.marker_columns m hm, hA] at hcol0
  obtain rfl := Option.some.inj hcol0
  have hup := Option.some.inj ((d.marker_data m hm).upper_at.symm.trans hup0)
  have := (d.marker_data m hm).upper_left
  rw [hup, hul0] at this
  exact (Option.some.inj this).symm

theorem lift_inj {C t a b : Row} (ha : C ≤ a) (hb : C ≤ b)
    (h : Row.lift C t a = Row.lift C t b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (ne_of_lt (Row.lift_strictMono ha hab))
  · exact hab
  · exact absurd h.symm (ne_of_lt (Row.lift_strictMono hb hab))

end WyPto.Mountain

#print axioms WyPto.Mountain.kappa1_of_marker
#print axioms WyPto.Mountain.kappa1_lt_marker
#print axioms WyPto.Mountain.wmarker_at_row
#print axioms WyPto.Mountain.wmarker_row_x0
#print axioms WyPto.Mountain.sourceParent_eq_weak
#print axioms WyPto.Mountain.lift_inj
