import WyPto.Mountain.BetaStep
import WyPto.Mountain.SegFill

/-!
# Left references of the form `below` (notes/41-lean.md §6, `HypCand`, left references)

`LeftBelow M X c`: the left reference of `c` is the node of column `X` below the row of `c`.
Two cells of this form with the same column and row have the same left reference
(`LeftBelow.left_eq`). Fill cells have this form over the parent column
(`cand_gap_leftBelow`), and so does the `copyEdge` of a node whose left reference is at or right
of the root column (`copyEdge_leftBelow`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The left reference of `c` is the node `below` the row of `c` in column `X`. -/
def LeftBelow (M : Mountain) (X : Nat) (c : Cell) : Prop :=
  ∃ r, c.left = some r ∧ below M X c.row = .ok r

theorem LeftBelow.left_eq {M : Mountain} {X : Nat} {c c' : Cell} (h : LeftBelow M X c)
    (h' : LeftBelow M X c') (hrow : c.row = c'.row) : c.left = c'.left := by
  obtain ⟨r, hr, hb⟩ := h
  obtain ⟨r', hr', hb'⟩ := h'
  rw [hrow, hb'] at hb
  rw [hr, hr', Except.ok.inj hb]

/-- `below` reads only the column `X`. -/
theorem LeftBelow.congr {M M' : Mountain} {X : Nat} {c : Cell} (h : LeftBelow M X c)
    (hX : M'[X]? = M[X]?) : LeftBelow M' X c := by
  obtain ⟨r, hr, hb⟩ := h
  refine ⟨r, hr, ?_⟩
  have : below M' X c.row = below M X c.row := by
    simp only [OmegaY.Expansion.below, columnAt, OmegaY.Expansion.lookup, Canonical.cellAt, hX]
  rw [this]; exact hb

/-- **A fill candidate has its left reference `below` its row in the parent column.** -/
theorem cand_gap_leftBelow {mountain : Mountain} {marked : Array (List Ref)}
    {references : List Ref} {sourceColumn shift rootColumn : Nat}
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {c : Cell} (hc : c ∈ d.candidates)
    (h1 : (d.marker_data m hm).current.row < c.row)
    (h2 : c.row ≤ (d.marker_data m hm).targetCell.row) :
    LeftBelow mountain ((d.marker_data m hm).sourceParent.column + shift) c ∧
      ∃ i, c.left = some ⟨(d.marker_data m hm).sourceParent.column + shift, i⟩ := by
  have hfc := ColumnCopyData.cand_gap d hm hc h1 h2
  have hPV := ColumnCopyData.column_valid_of d.ambient_valid (d.marker_data m hm).parent_nodes
  obtain ⟨i, parent, upper, hp, hu, _, _, hpc, hcu, _, hceq⟩ :=
    fillCells_cell hPV.rows_strict (d.marker_data m hm).target_at (le_refl _) hfc
  have hleft : c.left = some ⟨(d.marker_data m hm).sourceParent.column + shift, i⟩ := by
    rw [hceq]
  exact ⟨⟨_, hleft, fill_left_below d.ambient_valid (d.marker_data m hm).parent_nodes hp hu hpc
    hcu⟩, i, hleft⟩

/-- **The copy of a node whose left reference is at or right of the root column.** -/
theorem copyEdge_leftBelow {M : Mountain} {src : Ref} {shift root : Nat} {row : Row} {c : Cell}
    (h : copyEdge M src shift root row = .ok c) {sc : Cell} (hs : lookup M src = .ok sc)
    (hne : sc.row ≠ 0) {op : Ref} (hl : sc.left = some op) (hroot : root ≤ op.column) :
    LeftBelow M (op.column + shift) c := by
  have hrow := copyEdge_return_row h
  rcases copyEdge_left_cases h hs hne hl with ⟨hlt, _⟩ | ⟨_, r, hb, hcl⟩
  · omega
  · exact ⟨r, hcl, by rw [hrow]; exact hb⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.LeftBelow.left_eq
#print axioms WyPto.Mountain.LeftBelow.congr
#print axioms WyPto.Mountain.cand_gap_leftBelow
#print axioms WyPto.Mountain.copyEdge_leftBelow
