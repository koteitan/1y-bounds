import WyPto.Mountain.FillLeft
import WyPto.Mountain.GapRows

/-!
# The fill part of a segment (notes/41-lean.md §6, `HypCand`, left references)

In the segment of a marker `m` (row `C`, target `κ`), the cells with rows in `(C, κ]` are exactly
the cells of `fillCells` over the parent column `col q + shift` (`q` the left reference of the node
above `m`), between the rows `C` and `κ`:

* `segment_fill`: the `fill` call of the segment returns `fillCells`.
* `fillCells_subset_segment`: those cells are cells of the segment.
* `segment_gap`: a cell of the segment with row in `(C, κ]` is one of them.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}

theorem column_valid_of (hValid : MountainValid mountain) {column : Nat} {nodes : Column}
    (h : mountain[column]? = some nodes) : ColumnValid mountain column nodes := by
  obtain ⟨hc, hEq⟩ := Array.getElem?_eq_some_iff.mp h
  exact hEq ▸ hValid column hc

/-- The `fill` of a segment is `fillCells` over the shifted parent column. -/
theorem segment_fill
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) :
    fill mountain ⟨sourceColumn, m.index + 1⟩ shift (d.marker_data m hm).current.row
        (d.marker_data m hm).targetCell.row =
      .ok (fillCells (d.marker_data m hm).parentNodes
        ((d.marker_data m hm).sourceParent.column + shift) (d.marker_data m hm).current.row
        (d.marker_data m hm).targetCell.row) := by
  let s := d.marker_data m hm
  have hsrc : lookup mountain ⟨sourceColumn, m.index + 1⟩ = .ok s.upper :=
    lookup_ok_iff.mpr (show CellAt mountain ⟨sourceColumn, m.index + 1⟩ s.upper from
      ⟨d.sources, d.source_column, s.upper_at⟩)
  have hPV := column_valid_of d.ambient_valid s.parent_nodes
  have hstrict : FillRowsStrict s.parentNodes := hPV.rows_strict
  have hleft : s.sourceParent.column < sourceColumn :=
    (d.source_valid.stored_valid _ _ _ s.upper_at s.upper_left).1
  exact fill_eq_cells hsrc s.upper_left s.parent_nodes hstrict s.target_at (le_refl _)
    (Nat.add_lt_add_right hleft shift)

theorem segment_parts_fill
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) :
    ∃ copied path, d.segment m = [copied] ++ path ++
        fillCells (d.marker_data m hm).parentNodes
          ((d.marker_data m hm).sourceParent.column + shift) (d.marker_data m hm).current.row
          (d.marker_data m hm).targetCell.row ∧
      copied.row = (d.marker_data m hm).current.row ∧
      ((d.marker_data m hm).targetCell.row :: path.map Cell.row).Pairwise (· < ·) := by
  let s := d.marker_data m hm
  obtain ⟨copied, path, gap, _, hrow, _, _, hgapRun, hRun, _, hpair, _⟩ :=
    copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top references (d.bucket.map Ref.index) s.current_at s.upper_at s.upper_left
      s.parent_nodes s.target_at s.reference s.target_lower (rootColumn := rootColumn)
  have hseg := d.segment_run hm
  rw [hRun] at hseg
  have hgap : gap = fillCells s.parentNodes (s.sourceParent.column + shift) s.current.row
      s.targetCell.row := Except.ok.inj (hgapRun.symm.trans (segment_fill d hm))
  refine ⟨copied, path, ?_, hrow, hpair⟩
  rw [← hgap]
  exact (Except.ok.inj hseg).symm

/-- Every fill cell is a cell of the segment. -/
theorem fillCells_subset_segment
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {c : Cell}
    (hc : c ∈ fillCells (d.marker_data m hm).parentNodes
      ((d.marker_data m hm).sourceParent.column + shift) (d.marker_data m hm).current.row
      (d.marker_data m hm).targetCell.row) :
    c ∈ d.segment m := by
  obtain ⟨copied, path, hseg, _, _⟩ := segment_parts_fill d hm
  rw [hseg]
  exact List.mem_append_right _ hc

/-- A cell of the segment with row in `(C, κ]` is a fill cell. -/
theorem segment_gap
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {c : Cell} (hc : c ∈ d.segment m)
    (h1 : (d.marker_data m hm).current.row < c.row)
    (h2 : c.row ≤ (d.marker_data m hm).targetCell.row) :
    c ∈ fillCells (d.marker_data m hm).parentNodes
      ((d.marker_data m hm).sourceParent.column + shift) (d.marker_data m hm).current.row
      (d.marker_data m hm).targetCell.row := by
  obtain ⟨copied, path, hseg, hrow, hpair⟩ := segment_parts_fill d hm
  rw [hseg] at hc
  rcases List.mem_append.mp hc with h | h
  · rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton.mp h, hrow] at h1
      exact absurd h1 (lt_irrefl _)
    · have hgt := (List.pairwise_cons.mp hpair).1 c.row (List.mem_map.mpr ⟨c, h, rfl⟩)
      exact absurd h2 (not_le_of_gt hgt)
  · exact h

/-- The target of a marker lies below every higher marker. -/
theorem target_lt_higher
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m m' : Ref} (hm : m ∈ d.bucket) (hm' : m' ∈ d.bucket) (h : m.index < m'.index) :
    (d.marker_data m hm).targetCell.row < (d.marker_data m' hm').current.row := by
  obtain ⟨scale, h1, h2⟩ := d.reference_caps m hm m' hm' h
  exact lt_of_lt_of_le h1 h2

/-- The marker of a segment is determined by the row of any of its cells. -/
theorem segment_marker_of_row
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m₁ m₃ : Ref} (hm₁ : m₁ ∈ d.bucket) (hm₃ : m₃ ∈ d.bucket) {c : Cell}
    (hc : c ∈ d.segment m₃) (hlo : (d.marker_data m₁ hm₁).current.row ≤ c.row)
    (hhi : ∀ m (hm : m ∈ d.bucket), m₁.index < m.index →
      c.row < (d.marker_data m hm).current.row) :
    m₃ = m₁ := by
  have hidx : m₃.index = m₁.index := by
    rcases Nat.lt_trichotomy m₃.index m₁.index with h | h | h
    · exact absurd hlo (not_le_of_gt (d.segment_lt_marker hm₃ hm₁ h c hc))
    · exact h
    · exact absurd ((d.segment_bounds hm₃).2.2 c hc) (not_le_of_gt (hhi m₃ hm₃ h))
  have h3 := d.marker_columns m₃ hm₃
  have h1 := d.marker_columns m₁ hm₁
  cases m₃
  cases m₁
  simp only at hidx h3 h1
  rw [hidx, h3, h1]

/-- **A candidate with row in `(C, κ]` is a fill cell of the segment of `m`.** -/
theorem cand_gap
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {c : Cell} (hc : c ∈ d.candidates)
    (h1 : (d.marker_data m hm).current.row < c.row)
    (h2 : c.row ≤ (d.marker_data m hm).targetCell.row) :
    c ∈ fillCells (d.marker_data m hm).parentNodes
      ((d.marker_data m hm).sourceParent.column + shift) (d.marker_data m hm).current.row
      (d.marker_data m hm).targetCell.row := by
  obtain ⟨m₃, hm₃, hcm⟩ := List.mem_flatMap.mp hc
  have he := segment_marker_of_row d hm hm₃ hcm (le_of_lt h1)
    (fun m' hm' hlt => lt_of_le_of_lt h2 (target_lt_higher d hm hm' hlt))
  subst he
  exact segment_gap d hm hcm h1 h2

end ColumnCopyData

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.segment_fill
#print axioms WyPto.Mountain.ColumnCopyData.fillCells_subset_segment
#print axioms WyPto.Mountain.ColumnCopyData.segment_gap
#print axioms WyPto.Mountain.ColumnCopyData.cand_gap
