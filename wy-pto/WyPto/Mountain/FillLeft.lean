import WyPto.Mountain.FillRows

/-!
# The cells of `fill` (notes/41-lean.md §6, `HypCand`, left references)

A cell of `fillCells nodes column low high` is `⟨γ, 0, some ⟨column, i⟩⟩`, where `nodes[i]` is the
parent row `β ∈ [low, high)`, `γ = bump(β, d)` is on the ladder from `β` to the next row `β⁺`, so
`β < γ ≤ β⁺`, and `⟨column, i⟩` is the node `below` the row `γ` in that column (`fillCells_cell`,
`fill_left_below`). Conversely every such ladder cell is a cell of `fill` (`mem_fillCells`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- **The shape of a fill cell.** -/
theorem fillCells_cell {nodes : Column} {column : Nat} {low high : Row} {cell : Cell}
    (hstrict : FillRowsStrict nodes) {capIndex : Nat} {cap : Cell}
    (hcap : nodes[capIndex]? = some cap) (hhigh : high ≤ cap.row)
    (h : cell ∈ fillCells nodes column low high) :
    ∃ i parent upper, nodes[i]? = some parent ∧ nodes[i + 1]? = some upper ∧
      low ≤ parent.row ∧ parent.row < high ∧ parent.row < cell.row ∧ cell.row ≤ upper.row ∧
      (∃ d, cell.row = Row.bump parent.row d) ∧ cell = ⟨cell.row, 0, some ⟨column, i⟩⟩ := by
  unfold fillCells at h
  obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp h
  have hi' := List.mem_range.mp hi
  have hread : nodes[i]? = some nodes[i] := Array.getElem?_eq_getElem hi'
  unfold fillChunk at hmem
  simp only [hread, Option.getD_some] at hmem
  split at hmem
  · rename_i hc
    obtain ⟨upper, hupper, hlt, _⟩ := fill_successor hstrict hcap hhigh hread hc.2
    simp only [hupper, Option.getD_some] at hmem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨e, he, hbump⟩ := Row.mem_fillLadder.mp hrow
    obtain ⟨h1, h2, _⟩ := (mem_ladder_iff hlt).mp ⟨e, he, hbump.symm⟩
    exact ⟨i, nodes[i], upper, hread, hupper, hc.1, hc.2, h1, h2, ⟨e, hbump.symm⟩, rfl⟩
  · simp at hmem

/-- **Every ladder cell is a fill cell.** -/
theorem mem_fillCells {nodes : Column} {column : Nat} {low high : Row} {i : Nat}
    {parent upper : Cell} (hp : nodes[i]? = some parent) (hu : nodes[i + 1]? = some upper)
    (hlow : low ≤ parent.row) (hhigh : parent.row < high) {γ : Row}
    (hlt : parent.row < upper.row) (h1 : parent.row < γ) (h2 : γ ≤ upper.row)
    (hd : ∃ d, γ = Row.bump parent.row d) :
    (⟨γ, 0, some ⟨column, i⟩⟩ : Cell) ∈ fillCells nodes column low high := by
  unfold fillCells
  have hi : i < nodes.size := (Array.getElem?_eq_some_iff.mp hp).1
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold fillChunk
  simp only [hp, hu, Option.getD_some, if_pos (And.intro hlow hhigh)]
  obtain ⟨e, he, hγ⟩ := (mem_ladder_iff hlt).mpr ⟨h1, h2, hd⟩
  exact List.mem_map.mpr ⟨γ, Row.mem_fillLadder.mpr ⟨e, he, hγ.symm⟩, rfl⟩

/-- The left reference of a fill cell is the node `below` its row. -/
theorem fill_left_below {mountain : Mountain} (hValid : MountainValid mountain) {column i : Nat}
    {nodes : Column} (hNodes : mountain[column]? = some nodes) {parent upper : Cell}
    (hp : nodes[i]? = some parent) (hu : nodes[i + 1]? = some upper) {γ : Row}
    (h1 : parent.row < γ) (h2 : γ ≤ upper.row) :
    below mountain column γ = .ok ⟨column, i⟩ :=
  below_eq_of_adjacent hValid hNodes hp hu h1 h2

end WyPto.Mountain

#print axioms WyPto.Mountain.fillCells_cell
#print axioms WyPto.Mountain.mem_fillCells
#print axioms WyPto.Mountain.fill_left_below
