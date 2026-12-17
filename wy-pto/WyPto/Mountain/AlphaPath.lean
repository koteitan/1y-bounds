import WyPto.Mountain.CopyTwoLeg
import WyPto.Mountain.GenRows

/-!
# Weak paths through copied markers (notes/41-lean.md §6, `HypCand` step 4; 11-ss Lemma 10.22 (α))

In a state of a copy block, take a marker `m` of generation `g` (row `C`, window `[C, κ]`) and a
row `η ∈ [C, κ]` of the boundary column `X`. Then the copy of `m` has a node of row `η`, and
from it the copied weak-parent chain of `m` runs, in row `η`, down to the node of row `η` of the
boundary column: a `ForwardWeakPath` of the current mountain.

* `marker_row_in_boundary`: a marker row is a row of the boundary column.
* `rowIn_copy_window`: the copy of `m` has a node at every boundary row of its window.
* `alpha_path`: the copied weak path, by induction on `MarkerGen`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem MarkerGen.root_le {front : List Nat} {last : Nat} {p : Preparation front last}
    {m : Ref} {g : Nat} (h : MarkerGen p m g) : p.root.column ≤ m.column := by
  cases h with
  | root _ hm => exact le_of_eq hm.symm
  | step _ _ _ hlt _ _ _ => exact le_of_lt hlt

/-- A marker row is a row of the boundary column of every copy block. -/
theorem marker_row_in_boundary {front : List Nat} {last : Nat} (p : Preparation front last)
    {block : Nat} {start : Mountain} {references : List Ref} {next : Nat} {ambient : Mountain}
    (state : DynamicBlockState p block start references next ambient)
    {y : Nat} {m : Ref} (hbucket : BucketMem p.marked y m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) :
    RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) cell.row := by
  obtain ⟨nodes, index, lower, hnodes, hlower, hindex, hrow⟩ :=
    p.marker_root_prefix_read hbucket (cellAt_ok_iff.mpr hcell)
  obtain ⟨ref, cell', hread, hcol, hrow'⟩ := state.boundary_rows hnodes hlower hindex
  obtain ⟨col, hcolA, hcell'⟩ := cellAt_ok_iff.mp hread
  have hsize := state.start_size
  have hbound : ref.column < start.size := (Array.getElem?_eq_some_iff.mp hcolA).1
  have hpres := state.start_preserved ref.column hbound
  rw [hcolA] at hpres
  refine ⟨col, ?_, ref.index, cell', hcell', by rw [hrow', hrow]⟩
  rw [← hpres, hcol]
  congr 1
  omega

/-- **Boundary rows of a window are rows of the copy.** In a state of the copy block, for a
marker `m` of generation `g` already copied (row `C`, window `[C, κ]`), every row `η ∈ [C, κ]` of
the boundary column is a row of the copy of `m`. -/
theorem rowIn_copy_window {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient)
    {g : Nat} {m : Ref} (hgen : MarkerGen p m g) (hmn : m.column < next) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt ambient references cell.row = .ok κ) {η : Row} (h1 : cell.row ≤ η)
    (h2 : η ≤ κ)
    (hX : RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) η) :
    RowIn ambient (m.column + block * (p.reduced.size - 1 - p.root.column)) η := by
  cases hgen with
  | root _ hm =>
    rw [hm]
    exact hX
  | step _ q g' hlt hbucket hweak hq =>
    have hG := gwindow_dynamic p hLast state history (g' + 1) m
      (MarkerGen.step m q g' hlt hbucket hweak hq) hmn cell hcell κ hκ
    rcases eq_or_lt_of_le h1 with heq | hCη
    · -- `η = C`: the copied marker itself
      subst heq
      obtain ⟨before, column, d, hrun, hpres, hsrc, _, _, _, _, hcolA⟩ :=
        state.prior_column_data history hLast hlt hmn
      have hm : m ∈ d.bucket := hbucket
      obtain ⟨copied, upperPath, gap, hseg, hcrow, _⟩ := ColumnCopyData.segment_parts d hm
      have hcur : (d.marker_data m hm).current = cell := by
        obtain ⟨column1, hcol1, hcell1⟩ := hcell
        rw [hcol1] at hsrc
        have hs : column1 = d.sources := Option.some.inj hsrc
        subst hs
        have := (d.marker_data m hm).current_at
        rw [hcell1] at this
        exact (Option.some.inj this).symm
      have hmemc : copied ∈ d.candidates :=
        ColumnCopyData.mem_candidates_of_segment d hm (by rw [hseg]; simp)
      have hrowmem : copied.row ∈ column.toList.map Cell.row :=
        (ColumnCopyData.copyColumn_row_mem d hrun copied.row).mpr
          (List.mem_map.mpr ⟨copied, hmemc, rfl⟩)
      obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hrowmem
      obtain ⟨k, hk⟩ := List.getElem_of_mem hc
      refine ⟨column, hcolA, k, c, ?_, by rw [hcr, hcrow, hcur]⟩
      rw [Array.getElem?_eq_some_iff]
      exact ⟨by simpa using hk.1, by simpa using hk.2⟩
    · -- `C < η`: the top of the base interval below `η`
      obtain ⟨Xcol, hXcol, kη, xη, hxη, hxηrow⟩ := hX
      obtain ⟨Xcol', hXcol', kC, xC, hxC, hxCrow⟩ := marker_row_in_boundary p state hbucket hcell
      rw [hXcol] at hXcol'
      obtain rfl := Option.some.inj hXcol'
      have hXsize : p.root.column + block * (p.reduced.size - 1 - p.root.column) < ambient.size :=
        (Array.getElem?_eq_some_iff.mp hXcol).1
      have hXV : ColumnValid ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column))
          Xcol := by
        have := state.ambient_valid _ hXsize
        rw [(Array.getElem?_eq_some_iff.mp hXcol).2] at this
        exact this
      have hkCη : kC < kη := by
        by_contra hn
        rcases Nat.lt_or_ge kη kC with h | h
        · have := hXV.rows_strict _ _ _ _ hxη hxC h
          rw [hxηrow, hxCrow] at this
          exact absurd hCη (not_lt_of_gt this)
        · have he : kC = kη := by omega
          rw [he, hxη] at hxC
          obtain rfl := Option.some.inj hxC
          rw [hxηrow] at hxCrow
          exact absurd hxCrow (ne_of_gt hCη)
      obtain ⟨lower, hlower⟩ : ∃ lower, Xcol[kη - 1]? = some lower :=
        ⟨Xcol[kη - 1]'(by have := (Array.getElem?_eq_some_iff.mp hxη).1; omega),
          Array.getElem?_eq_getElem _⟩
      have hk1 : kη - 1 + 1 = kη := by omega
      have hlu : lower.row < xη.row := hXV.rows_strict _ _ _ _ hlower hxη (by omega)
      have hCl : cell.row ≤ lower.row := by
        rcases eq_or_lt_of_le (show kC ≤ kη - 1 by omega) with he | hlt'
        · rw [he, hlower] at hxC
          obtain rfl := Option.some.inj hxC
          exact le_of_eq hxCrow.symm
        · have := hXV.rows_strict _ _ _ _ hxC hlower hlt'
          rw [hxCrow] at this
          exact le_of_lt this
      obtain ⟨_, htop⟩ := hG Xcol (kη - 1) lower xη hXcol hlower (by rw [hk1]; exact hxη) hlu hCl
        (by rw [hxηrow]; exact h2)
      rw [hxηrow] at htop
      exact htop

/-- Rows identify indices in a strictly increasing column. -/
theorem index_eq_of_row_eq {nodes : Column}
    (hstrict : ∀ (i j : Nat) (a b : Cell), nodes[i]? = some a → nodes[j]? = some b → i < j →
      a.row < b.row)
    {i j : Nat} {a b : Cell} (ha : nodes[i]? = some a) (hb : nodes[j]? = some b)
    (hrow : a.row = b.row) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hrow (ne_of_lt (hstrict i j a b ha hb h))
  · exact h
  · exact absurd hrow.symm (ne_of_lt (hstrict j i b a hb ha h))

/-- **The copied weak path** (11-ss Lemma 10.22 (α), path part). In a state of the copy block,
for a marker `m` of generation `g` already copied (row `C`, window `[C, κ]`) and a row
`η ∈ [C, κ]` of the boundary column `X` (node `⟨X, kη⟩`), the node of row `η` in the copy of
`m` is reached from `⟨X, kη⟩` by a forward weak path of the current mountain. -/
theorem alpha_path {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) :
    ∀ g m, MarkerGen p m g → m.column < next → ∀ cell, CellAt p.reduced m cell → ∀ κ,
      referenceAt ambient references cell.row = .ok κ → ∀ η, cell.row ≤ η → η ≤ κ →
      ∀ (Xcol : Column) (kη : Nat) (xη : Cell),
        ambient[p.root.column + block * (p.reduced.size - 1 - p.root.column)]? = some Xcol →
        Xcol[kη]? = some xη → xη.row = η →
      ∀ (Ycol : Column) (a : Nat) (ya : Cell),
        ambient[m.column + block * (p.reduced.size - 1 - p.root.column)]? = some Ycol →
        Ycol[a]? = some ya → ya.row = η →
      ForwardWeakPath ambient ⟨p.root.column + block * (p.reduced.size - 1 - p.root.column), kη⟩
        ⟨m.column + block * (p.reduced.size - 1 - p.root.column), a⟩ := by
  intro g m hgen
  induction hgen with
  | root m hm =>
    intro _ cell _ κ _ η _ _ Xcol kη xη hX hxη hxrow Ycol a ya hY hya hyrow
    rw [hm] at hY ⊢
    rw [hX] at hY
    obtain rfl := Option.some.inj hY
    have hXsize : p.root.column + block * (p.reduced.size - 1 - p.root.column) < ambient.size :=
      (Array.getElem?_eq_some_iff.mp hX).1
    have hXV : ColumnValid ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column))
        Xcol := by
      have := state.ambient_valid _ hXsize
      rw [(Array.getElem?_eq_some_iff.mp hX).2] at this
      exact this
    have hak : a = kη := index_eq_of_row_eq hXV.rows_strict hya hxη (by rw [hyrow, hxrow])
    subst hak
    exact ForwardWeakPath.root
  | step m q g hlt hbucket hweak hq ih =>
    intro hmn cell hcell κ hκ η h1 h2 Xcol kη xη hX hxη hxrow Ycol a ya hY hya hyrow
    obtain ⟨column0, cell0, upper0, qcell, hcol0, hcell0, _, _, hqm, hqcell, hqrow⟩ :=
      weakParent_iff_twoLeg.mp hweak
    have hcc : cell = cell0 := by
      obtain ⟨column1, hcol1, hcell1⟩ := hcell
      rw [hcol0] at hcol1
      obtain rfl := Option.some.inj hcol1
      rw [hcell0] at hcell1
      exact (Option.some.inj hcell1).symm
    subst hcc
    have hqn : q.column < next := lt_trans hqm hmn
    have hκq : referenceAt ambient references qcell.row = .ok κ := by rw [hqrow]; exact hκ
    have hXrow : RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) η :=
      ⟨Xcol, hX, kη, xη, hxη, hxrow⟩
    obtain ⟨Pcol, hP, b, pb, hpb, hpbrow⟩ := rowIn_copy_window p hLast state history hq hqn
      hqcell hκq (by rw [hqrow]; exact h1) h2 hXrow
    have path := ih hqn qcell hqcell κ hκq η (by rw [hqrow]; exact h1) h2 Xcol kη xη hX hxη
      hxrow Pcol b pb hP hpb hpbrow
    have edge := copy_twoLeg p hLast state history hlt hmn hbucket hweak (MarkerGen.root_le hq)
      hcell hκ h1 h2 hY hya hyrow hP hpb hpbrow
    exact ForwardWeakPath.step path edge

/-- **Copied markers are markers of the next preparation, of the same generation** (11-ss
Lemma 10.22 (α)). Let `p'` be a preparation whose reduced mountain is the result `ambient` of the
copy block `block` of `p` and whose root column is the boundary column `X` of that block. For a
marker `m` of `p` of generation `g` (row `C`, window `[C, κ]`) and a row `η ∈ [C, κ]` of `X` at
or below the root of `p'`, the node of row `η` of the copy of `m` is a marker of `p'` of
generation `g`. -/
theorem alpha_gen {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {front' : List Nat} {last' : Nat} (p' : Preparation front' last')
    {block : Nat} {start : Mountain} {references : List Ref} {ambient : Mountain}
    (state : DynamicBlockState p block start references p.reduced.size ambient)
    (history : CopyRunHistory p block start references p.reduced.size ambient)
    (hD : p'.reduced = ambient)
    (hRt : p'.root.column = p.root.column + block * (p.reduced.size - 1 - p.root.column)) :
    ∀ g m, MarkerGen p m g → ∀ cell, CellAt p.reduced m cell → ∀ κ,
      referenceAt ambient references cell.row = .ok κ → ∀ η, cell.row ≤ η → η ≤ κ →
      ∀ (Xcol : Column) (kη : Nat) (xη : Cell),
        ambient[p.root.column + block * (p.reduced.size - 1 - p.root.column)]? = some Xcol →
        Xcol[kη]? = some xη → xη.row = η → kη ≤ p'.root.index →
      ∀ (Ycol : Column) (a : Nat) (ya : Cell),
        ambient[m.column + block * (p.reduced.size - 1 - p.root.column)]? = some Ycol →
        Ycol[a]? = some ya → ya.row = η →
      MarkerGen p' ⟨m.column + block * (p.reduced.size - 1 - p.root.column), a⟩ g := by
  intro g m hgen
  induction hgen with
  | root m hm =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact MarkerGen.root _ (by simp only; rw [hm, hRt])
  | step m q g hlt hbucket hweak hq ih =>
    intro cell hcell κ hκ η h1 h2 Xcol kη xη hX hxη hxrow hkη Ycol a ya hY hya hyrow
    have hmn : m.column < p.reduced.size := by
      obtain ⟨column1, hcol1, _⟩ := hcell
      exact (Array.getElem?_eq_some_iff.mp hcol1).1
    obtain ⟨column0, cell0, upper0, qcell, hcol0, hcell0, _, _, hqm, hqcell, hqrow⟩ :=
      weakParent_iff_twoLeg.mp hweak
    have hcc : cell = cell0 := by
      obtain ⟨column1, hcol1, hcell1⟩ := hcell
      rw [hcol0] at hcol1
      obtain rfl := Option.some.inj hcol1
      rw [hcell0] at hcell1
      exact (Option.some.inj hcell1).symm
    subst hcc
    have hqn : q.column < p.reduced.size := lt_trans hqm hmn
    have hκq : referenceAt ambient references qcell.row = .ok κ := by rw [hqrow]; exact hκ
    have hXrow : RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) η :=
      ⟨Xcol, hX, kη, xη, hxη, hxrow⟩
    obtain ⟨Pcol, hP, b, pb, hpb, hpbrow⟩ := rowIn_copy_window p hLast state history hq hqn
      hqcell hκq (by rw [hqrow]; exact h1) h2 hXrow
    have hgq := ih qcell hqcell κ hκq η (by rw [hqrow]; exact h1) h2 Xcol kη xη hX hxη hxrow hkη
      Pcol b pb hP hpb hpbrow
    have path := alpha_path p hLast state history (g + 1) m
      (MarkerGen.step m q g hlt hbucket hweak hq) hmn cell hcell κ hκ η h1 h2 Xcol kη xη hX hxη
      hxrow Ycol a ya hY hya hyrow
    have edge := copy_twoLeg p hLast state history hlt hmn hbucket hweak (MarkerGen.root_le hq)
      hcell hκ h1 h2 hY hya hyrow hP hpb hpbrow
    rw [← hD] at path edge
    rw [← hRt] at path
    have hlt' : p'.root.column < m.column + block * (p.reduced.size - 1 - p.root.column) := by
      rw [hRt]; omega
    have hbucket' : BucketMem p'.marked (m.column + block * (p.reduced.size - 1 - p.root.column))
        ⟨m.column + block * (p.reduced.size - 1 - p.root.column), a⟩ := by
      apply p'.marker_iff.mpr
      refine ⟨rfl, hlt', ⟨ya, Ycol, by rw [hD]; exact hY, hya⟩, kη, hkη, path⟩
    exact MarkerGen.step _ _ g hlt' hbucket' (weakParent_iff_twoLeg.mpr edge) hgq

end WyPto.Mountain

#print axioms WyPto.Mountain.marker_row_in_boundary
#print axioms WyPto.Mountain.rowIn_copy_window
#print axioms WyPto.Mountain.alpha_path
#print axioms WyPto.Mountain.alpha_gen
