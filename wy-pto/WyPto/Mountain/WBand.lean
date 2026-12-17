import WyPto.Mountain.Beta
import WyPto.Mountain.WBoundary
import WyPto.Mountain.CandBand
import WyPto.Mountain.YNode

/-!
# Where the markers of `W(s)` lie (notes/41-lean.md §6, `HypCand`)

Under `WLink`, every marker `Z` of `W(s)` right of its root column lies in the window
`[C, κ₁(C)]` of a marker `m` of `s` in the column `Z.column - w` (`wmarker_window`, from `beta`
and `markerGen_of_bucket`). Here `κ₁(C)` is the reference row of `C` in the copy block `1`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem wmarker_window {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') (hW : WLink p hl p')
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {Z : Ref} (hZ : BucketMem p'.marked Z.column Z) (hZcol : p'.root.column < Z.column)
    {zc : Cell} (hzc : CellAt (p.physicalBlock hl 1) Z zc) :
    ∃ m cell κ, BucketMem p.marked (Z.column - (p.reduced.size - 1 - p.root.column)) m ∧
      CellAt p.reduced m cell ∧ referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ ∧
      cell.row ≤ zc.row ∧ zc.row ≤ κ := by
  obtain ⟨g, hg⟩ := markerGen_of_bucket p' hZ
  have hlow := st1.next_lower
  have h := beta p hl p' st1 hist1 hW.reduced (by rw [hW.root_col]; omega) hW.root_lt g Z hg
    hZcol zc hzc
  simpa only [Nat.one_mul] using h

end WyPto.Mountain

#print axioms WyPto.Mountain.wmarker_window
