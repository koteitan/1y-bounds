import OmegaY.Expansion.ActualLowPhysicalCases

/-!
# The raw parent of a physical marker copy, with its row

Phyrion's `raw_parent_column_all` (ActualLowPhysicalCases.lean) gives the raw parent edge of the
physical copy of a marker, for every parent column including the root column. Here the
statement also returns the row of the raw parent: it is the row of the marker. With a parent in
the root column this identifies the raw parent as the node of the boundary column at the
marker row.

Adapted from Phyrion, WO-PTO-Lean, OmegaY/Expansion/ActualLowPhysicalCases.lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b (Apache-2.0).
Changes: the conclusion also states the cell and the row of the raw parent.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

namespace PhysicalMarkerRead

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start result : Mountain} {references : List Ref}
  {source : (Frame.ofMountain p.reduced).Node}
  {copy : EffectiveCopyOccurrence p block start references source result}
  (physical : PhysicalMarkerRead copy)

theorem raw_parent_low_row (hLast : 1 < last)
    (hMarked : BucketMem p.marked source.1.val (Frame.ref source))
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P source = some parent) :
    ∃ (reference : Ref) (lowCell : Cell), RawRefEdge result physical.outputRef reference ∧
      reference.column = parent.1.val + block * (p.reduced.size - 1 - p.root.column) ∧
      Canonical.cellAt result reference = .ok lowCell ∧
      lowCell.row = (Frame.ofMountain p.reduced).height source := by
  let F := Frame.ofMountain p.reduced
  let d := copy.data
  let md := d.marker_data (Frame.ref source) hMarked
  have hNormal := build_normal_of_success p.reduced_build
  have hReal := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered hParent).1.trans (Frame.P_value hNormal.toOrdered hParent).2)
  have hSources : p.reduced[source.1.val]? = some d.sources :=
    (copy.state.base_ambient source.1.val source.1.isLt).symm.trans d.source_column
  have hCurrent : md.current = F.cell source := Option.some.inj
    (md.current_at.symm.trans copy.read.source_at)
  obtain ⟨sourceUpper, hSourceUpper⟩ := hNormal.upper_of_parent hParent
  have hUpperAt : d.sources[source.2.val + 1]? = some (F.cell sourceUpper) := by
    have hRead := d.frame_source_read hSources (congrArg Fin.val (Frame.upper_spec hSourceUpper).1)
    simpa only [(Frame.upper_spec hSourceUpper).2] using hRead
  have hUpperCell : md.upper = F.cell sourceUpper := Option.some.inj (md.upper_at.symm.trans hUpperAt)
  obtain ⟨actualParent, hActualParent, hB, _, hStored⟩ := hNormal.upper_step source sourceUpper hReal hSourceUpper
  have he : actualParent = parent := Option.some.inj (hActualParent.symm.trans hParent)
  subst actualParent
  have hSourceParent : md.sourceParent = Frame.ref parent := Option.some.inj
    (md.upper_left.symm.trans (by simpa only [hUpperCell] using hStored))
  obtain ⟨actual, hActual, hParentBound, hSameRows⟩ := p.real_marker_parent hReal hMarked
  have he : actual = parent := Option.some.inj (hActual.symm.trans hParent)
  subst actual
  change F.height source = F.height parent at hSameRows
  have hSourceUpperRow : md.upper.row = Row.bump md.current.row 0 := by
    rw [hUpperCell, hCurrent]
    change F.height sourceUpper = Row.bump (F.height source) 0
    change F.height sourceUpper = Row.B (F.height source) (F.height parent) at hB
    simpa only [← hSameRows, Row.B_self] using hB
  have hRoot : p.root.column ≤ md.sourceParent.column := by
    rw [hSourceParent]
    exact hParentBound
  obtain ⟨hNoPremature, hPP, hPL⟩ := copy.state.column_data_parent_inputs hLast source.1.isLt d
  obtain ⟨lowIndex, lowCell, hLow, hLowRow⟩ := hPL (Frame.ref source) hMarked
  have hPhysicalRow : physical.cell.row = md.current.row :=
    physical.source_row.trans (congrArg Cell.row hCurrent).symm
  obtain ⟨upper, hUpperRead, _, hUpperLeft⟩ := d.physical_marker_upper
    hPP hPL hNoPremature copy.read.copy_run hMarked hSourceUpperRow hRoot hLow hLowRow
    physical.output_at hPhysicalRow
  let lowRef : Ref := ⟨md.sourceParent.column + block * (p.reduced.size - 1 - p.root.column), lowIndex⟩
  have hLowRead : Canonical.cellAt copy.before lowRef = .ok lowCell :=
    cellAt_ok_iff.mpr ⟨md.parentNodes, md.parent_nodes, hLow⟩
  have hLowBound : lowRef.column < copy.before.size := (Array.getElem?_eq_some_iff.mp md.parent_nodes).1
  have hPreserve : PreservesColumns copy.before result :=
    (PreservesColumns.push copy.before copy.column).trans copy.preserved
  have hLowResult : Canonical.cellAt result lowRef = .ok lowCell := (hPreserve.cellAt hLowBound).trans hLowRead
  have hActualUpper : Canonical.cellAt result
      ⟨physical.outputRef.column, physical.outputRef.index + 1⟩ = .ok upper := by
    exact (copy.preserved.cellAt
      (ref := ⟨physical.outputRef.column, physical.outputRef.index + 1⟩)
      (by simp [outputRef])).trans
      (cellAt_ok_iff.mpr ⟨copy.column, by simp [outputRef], hUpperRead⟩)
  refine ⟨lowRef, lowCell, ⟨physical.cell, upper, lowCell, physical.output_read,
    hActualUpper, hUpperLeft, hLowResult⟩, ?_, hLowResult, ?_⟩
  · change md.sourceParent.column + _ = _
    rw [hSourceParent]
    rfl
  · rw [hLowRow, hCurrent]
    rfl

end PhysicalMarkerRead
end OmegaY.Expansion

#print axioms OmegaY.Expansion.PhysicalMarkerRead.raw_parent_low_row
