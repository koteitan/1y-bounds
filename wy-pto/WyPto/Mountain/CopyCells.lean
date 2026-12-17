import WyPto.Mountain.FillRows

/-!
# Rows and left references of a copied column (notes/41-lean.md §6, `HypCand`)

`copyColumn` sorts the candidate cells by row and recomputes only their values
(`ColumnShape`). So the pairs (row, left reference) of the copied column are exactly the pairs
of the candidate cells:

* `copyColumn_rowLeft_mem`: `(ρ, ℓ)` is a pair of the column iff it is a pair of a candidate.
* `copyColumn_cell_of_candidate` / `candidate_of_copyColumn_cell`: the same, cell by cell.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The pair (row, left reference) of a cell. -/
def rowLeft (c : Cell) : Row × Option Ref := (c.row, c.left)

theorem map_rowLeft_of_shape {cells : List Cell} {column : Column}
    (h : ColumnShape cells column) :
    cells.map rowLeft = column.toList.map rowLeft := by
  have h1 := h.1
  have h2 := h.2
  have e1 : cells.map rowLeft = (cells.map Cell.row).zip (cells.map Cell.left) := by
    rw [List.zip_map']
    rfl
  have e2 : column.toList.map rowLeft =
      (column.toList.map Cell.row).zip (column.toList.map Cell.left) := by
    rw [List.zip_map']
    rfl
  rw [e1, e2, h1, h2]

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}
  (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)

/-- The (row, left) pairs of the copied column are the (row, left) pairs of the candidates. -/
theorem copyColumn_rowLeft_mem {column : Column}
    (h : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    (x : Row × Option Ref) :
    x ∈ column.toList.map rowLeft ↔ x ∈ d.candidates.map rowLeft := by
  obtain ⟨col', hRun, hShape, _⟩ := d.finish_input.finish
  rw [d.copyColumn_eq_finish, hRun] at h
  have he : col' = column := Except.ok.inj h
  subst he
  rw [← map_rowLeft_of_shape hShape]
  exact ((finishSort_perm _).map rowLeft).mem_iff

/-- Every candidate gives a cell of the copied column with the same row and left reference. -/
theorem copyColumn_cell_of_candidate {column : Column}
    (h : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    {cand : Cell} (hc : cand ∈ d.candidates) :
    ∃ (k : Nat) (cell : Cell), column[k]? = some cell ∧ cell.row = cand.row ∧
      cell.left = cand.left := by
  have hx : rowLeft cand ∈ column.toList.map rowLeft :=
    (copyColumn_rowLeft_mem d h _).mpr (List.mem_map.mpr ⟨cand, hc, rfl⟩)
  obtain ⟨cell, hcell, heq⟩ := List.mem_map.mp hx
  obtain ⟨k, hk⟩ := List.getElem_of_mem hcell
  refine ⟨k, cell, ?_, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  rw [Array.getElem?_eq_some_iff]
  refine ⟨by simpa using hk.1, ?_⟩
  simpa using hk.2

/-- Every cell of the copied column comes from a candidate with the same row and left
reference. -/
theorem candidate_of_copyColumn_cell {column : Column}
    (h : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    {k : Nat} {cell : Cell} (hk : column[k]? = some cell) :
    ∃ cand ∈ d.candidates, cand.row = cell.row ∧ cand.left = cell.left := by
  have hmem : cell ∈ column.toList := by
    rw [Array.getElem?_eq_some_iff] at hk
    obtain ⟨hlt, heq⟩ := hk
    rw [← heq]
    exact Array.getElem_mem_toList hlt
  have hx : rowLeft cell ∈ d.candidates.map rowLeft :=
    (copyColumn_rowLeft_mem d h _).mp (List.mem_map.mpr ⟨cell, hmem, rfl⟩)
  obtain ⟨cand, hc, heq⟩ := List.mem_map.mp hx
  exact ⟨cand, hc, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end ColumnCopyData

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.copyColumn_rowLeft_mem
#print axioms WyPto.Mountain.ColumnCopyData.copyColumn_cell_of_candidate
#print axioms WyPto.Mountain.ColumnCopyData.candidate_of_copyColumn_cell
