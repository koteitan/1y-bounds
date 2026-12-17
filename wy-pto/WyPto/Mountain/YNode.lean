import WyPto.Mountain.CopyCells
import WyPto.Mountain.SegFill

/-!
# The copied columns of a finished block (notes/41-lean.md §6, `HypCand`, left references)

In a finished block `b`, the column `y + b w` is the copy of the source column `y`: there is a
state `before` (the block before copying `y`) and copy data `d` of that run, and every node of
the column has the row and left reference of a candidate of `d` (`block_column_cand`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem block_column_cand {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {refs : List Ref} {D : Mountain}
    (history : CopyRunHistory p block start refs p.reduced.size D) {y : Nat}
    (hy1 : p.root.column < y) (hy2 : y < p.reduced.size) :
    ∃ (before : Mountain)
      (d : ColumnCopyData before p.marked refs y
        (block * (p.reduced.size - 1 - p.root.column)) p.root.column) (column : Column),
      DynamicBlockState p block start refs y before ∧
      NoPrematureOne d.sources ∧
      D[y + block * (p.reduced.size - 1 - p.root.column)]? = some column ∧
      PreservesColumns (before.push column) D ∧
      copyColumn before p.marked refs y (block * (p.reduced.size - 1 - p.root.column))
        p.root.column = .ok column ∧
      ∀ (k : Nat) (v : Cell), column[k]? = some v →
        ∃ cand ∈ d.candidates, cand.row = v.row ∧ cand.left = v.left := by
  obtain ⟨before, column, hState, hRun, hPres, hRead⟩ := history.column_read hy1 hy2
  obtain ⟨d, hNP, _⟩ := hState.column_data hLast hy2
  refine ⟨before, d, column, hState, hNP, hRead, hPres, hRun, ?_⟩
  intro k v hv
  exact ColumnCopyData.candidate_of_copyColumn_cell d hRun hv

end WyPto.Mountain

#print axioms WyPto.Mountain.block_column_cand
