import WyPto.Mountain.GenRows
import WyPto.Mountain.CopyCells

/-!
# (G) for the candidate cells of a column copy (notes/41-lean.md §6, `HypCand` steps 6–8)

`HypCand` compares candidate cells on a common state `R`, before the copied column exists.
The rows of the copied column are the candidate rows (`CopyCells`), and `gwindow_dynamic` applies
to the state after the copy (`DynamicBlockState.copy_next`, `CopyRunHistory.push`). So the
candidate rows satisfy (G) in every marker window:

* `CandRow d γ`: some candidate cell of `d` has row `γ`.
* `CandWindow A X P C κ g`: the form of `GWindow` for a row predicate `P`.
* `cand_window`: for a marker `m` of generation `g` of the source column, the candidate rows
  of any copy datum on `R` satisfy `CandWindow R X (CandRow d) C κ g` on `[C, κ]`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- Some candidate cell of `d` has row `γ`. -/
def CandRow {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
    {sourceColumn shift rootColumn : Nat}
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn) (γ : Row) :
    Prop :=
  ∃ c ∈ d.candidates, c.row = γ

/-- `GWindow` for a row predicate `P` in place of the rows of a column. -/
def CandWindow (A : Mountain) (X : Nat) (P : Row → Prop) (C κ : Row) (g : Nat) : Prop :=
  ∀ boundary k lower upper, A[X]? = some boundary → boundary[k]? = some lower →
    boundary[k + 1]? = some upper → lower.row < upper.row → C ≤ lower.row → upper.row ≤ κ →
    (∀ γ, lower.row ≤ γ → γ < upper.row → (P γ ↔ exc lower.row γ ≤ g)) ∧ P upper.row

/-- The rows of the copied column are the candidate rows. -/
theorem rowIn_push_iff_candRow {mountain : Mountain} {marked : Array (List Ref)}
    {references : List Ref} {sourceColumn shift rootColumn : Nat}
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {column : Column}
    (hrun : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    (hsize : mountain.size = sourceColumn + shift) (γ : Row) :
    RowIn (mountain.push column) (sourceColumn + shift) γ ↔ CandRow d γ := by
  have hpush : (mountain.push column)[sourceColumn + shift]? = some column := by
    rw [← hsize]; simp
  constructor
  · rintro ⟨nodes, hn, k, cell, hk, hrow⟩
    rw [hpush] at hn
    obtain rfl := Option.some.inj hn
    obtain ⟨cand, hmem, hcr, _⟩ := ColumnCopyData.candidate_of_copyColumn_cell d hrun hk
    exact ⟨cand, hmem, by rw [hcr, hrow]⟩
  · rintro ⟨cand, hmem, hrow⟩
    obtain ⟨k, cell, hk, hcr, _⟩ := ColumnCopyData.copyColumn_cell_of_candidate d hrun hmem
    exact ⟨column, hpush, k, cell, hk, by rw [hcr, hrow]⟩

/-- **(G) for candidate rows.** In a state of the copy block `block`, every copy datum of the
next column has candidate rows of the generation-`g` form in the window `[C, κ]` of a marker of
generation `g` of the source column. -/
theorem cand_window {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient)
    (hNext : next < p.reduced.size)
    (d : ColumnCopyData ambient p.marked references next
      (block * (p.reduced.size - 1 - p.root.column)) p.root.column)
    {g : Nat} {m : Ref} (hgen : MarkerGen p m g) (hmcol : m.column = next) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt ambient references cell.row = .ok κ) :
    CandWindow ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column))
      (CandRow d) cell.row κ g := by
  obtain ⟨column, hrun, _, _, _, _, state', _⟩ := state.copy_next hLast hNext
  have history' := history.push state hrun
  have hκ' : referenceAt (ambient.push column) references cell.row = .ok κ := by
    rw [state'.referenceAt_preserved, ← state.referenceAt_preserved]; exact hκ
  have hG := gwindow_dynamic p hLast state' history' g m hgen (by omega) cell hcell κ hκ'
  have hsize := state.size_eq
  have hXlt : p.root.column + block * (p.reduced.size - 1 - p.root.column) < ambient.size := by
    have := state.next_lower
    omega
  have hXeq : (ambient.push column)[p.root.column + block * (p.reduced.size - 1 - p.root.column)]?
      = ambient[p.root.column + block * (p.reduced.size - 1 - p.root.column)]? := by
    simp only [Array.getElem?_push, show p.root.column + block * (p.reduced.size - 1 - p.root.column)
      ≠ ambient.size from ne_of_lt hXlt, if_false]
  intro boundary k lower upper hX hk hk1 hlu hCl huκ
  rw [← hXeq] at hX
  obtain ⟨hin, hup⟩ := hG boundary k lower upper hX hk hk1 hlu hCl huκ
  rw [hmcol] at hin hup
  refine ⟨fun γ h1 h2 => ?_, ?_⟩
  · rw [← hin γ h1 h2]
    exact (rowIn_push_iff_candRow d hrun hsize γ).symm
  · exact (rowIn_push_iff_candRow d hrun hsize _).mp hup

end WyPto.Mountain

#print axioms WyPto.Mountain.rowIn_push_iff_candRow
#print axioms WyPto.Mountain.cand_window
