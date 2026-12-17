import OmegaY.Expansion.ActualEffectiveCopy
import OmegaY.Expansion.ActualRootInterval
import WyPto.Mountain.Lift

/-!
# The image row of an effective copy (notes/11-ss.md, Lemma 10.20 (a), row part)

In Phyrion1343/WO-PTO-Lean an effective copy of a source node `u` above its nearest marker
(row `C`, target row `κ`) has row `Row.lift C κ (row u)`. With the root interval
`[C, bump C degree)` of `C` (the notes' band `S_C`, see `Band.lean`):

* `row u < bump C degree` (that is, `row u ∈ S_C`, `row u > C`): the row is
  `κ + (-C + row u)`;
* `bump C degree ≤ row u` (no ascending root row whose band contains `u` above its root):
  the row is `row u`;
* the phantom marker (row `0`): the row is `row u`.

This is the formula `im_i(u)` of Lemma 10.20 (a).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem EffectiveCopyRead.target_row_eq
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {start ambient : Mountain} {references : List Ref}
    {sourceColumn shift rootColumn : Nat}
    {d : ColumnCopyData ambient p.marked references sourceColumn shift rootColumn}
    {sourceIndex : Nat} {sourceCell : Cell} {column : Column}
    (read : EffectiveCopyRead d sourceIndex sourceCell column)
    {rootIndex : Nat} {rootRow : Row}
    (a : ActualRootInterval p start ambient references rootIndex rootRow)
    (hrow : (d.marker_data read.marker read.marker_mem).current.row = rootRow) :
    (d.marker_data read.marker read.marker_mem).targetCell.row = a.target.row := by
  have h := (d.marker_data read.marker read.marker_mem).reference
  rw [hrow] at h
  exact Except.ok.inj (h.symm.trans a.ambient_query)

/-- Inside the band: `im(u) = κ + (-C + row u)`. -/
theorem EffectiveCopyRead.output_row_in_band
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {start ambient : Mountain} {references : List Ref}
    {sourceColumn shift rootColumn : Nat}
    {d : ColumnCopyData ambient p.marked references sourceColumn shift rootColumn}
    {sourceIndex : Nat} {sourceCell : Cell} {column : Column}
    (read : EffectiveCopyRead d sourceIndex sourceCell column)
    {rootIndex : Nat} {rootRow : Row}
    (a : ActualRootInterval p start ambient references rootIndex rootRow)
    (hrow : (d.marker_data read.marker read.marker_mem).current.row = rootRow) :
    read.outputCell.row = Row.add a.target.row (Row.gap rootRow sourceCell.row) := by
  rw [read.output_row, EffectiveCopyRead.target_row_eq read a hrow, hrow]
  rfl

/-- Above the band: `im(u) = row u`. -/
theorem EffectiveCopyRead.output_row_above_band
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {start ambient : Mountain} {references : List Ref}
    {sourceColumn shift rootColumn : Nat}
    {d : ColumnCopyData ambient p.marked references sourceColumn shift rootColumn}
    {sourceIndex : Nat} {sourceCell : Cell} {column : Column}
    (read : EffectiveCopyRead d sourceIndex sourceCell column)
    {rootIndex : Nat} {rootRow : Row}
    (a : ActualRootInterval p start ambient references rootIndex rootRow)
    (hrow : (d.marker_data read.marker read.marker_mem).current.row = rootRow)
    (habove : Row.bump rootRow a.degree ≤ sourceCell.row) :
    read.outputCell.row = sourceCell.row := by
  rw [read.output_row, EffectiveCopyRead.target_row_eq read a hrow, hrow]
  exact lift_eq_self_of_above_band a.target_lower a.target_below habove

/-- Above the phantom marker: `im(u) = row u`. -/
theorem EffectiveCopyRead.output_row_of_phantom
    {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
    {sourceColumn shift rootColumn : Nat}
    {d : ColumnCopyData mountain marked references sourceColumn shift rootColumn}
    {sourceIndex : Nat} {sourceCell : Cell} {column : Column}
    (read : EffectiveCopyRead d sourceIndex sourceCell column)
    (hzero : (d.marker_data read.marker read.marker_mem).current.row = 0) :
    read.outputCell.row = sourceCell.row := by
  have h := (d.marker_data read.marker read.marker_mem).reference
  rw [hzero] at h
  have ht : (d.marker_data read.marker read.marker_mem).targetCell.row = 0 :=
    Except.ok.inj (h.symm.trans d.reference_zero)
  rw [read.output_row, ht, hzero]
  exact Row.lift_identity (Row.zero_le _)

#print axioms EffectiveCopyRead.output_row_in_band
#print axioms EffectiveCopyRead.output_row_above_band
#print axioms EffectiveCopyRead.output_row_of_phantom

end WyPto.Mountain
