import WyPto.Mountain.CopyTwoLeg
import WyPto.Mountain.GenRows
import WyPto.Mountain.Band

/-!
# Cells of a copied column, for 11-ss Lemma 10.22 (β) (notes/41-lean.md §6, `HypCand` step 5)

* `ColumnCopyData.candidate_cases`: every candidate of a copied column lies in the window
  `[C, κ]` of some marker of the source column (the copied marker or a fill cell), or is a
  contour cell: the `copyEdge` of a source node `u` above the marker, placed at the row
  `Row.lift C κ (row u)`.
* `lift_cases`: for a marker row `C` with target `κ` and a row `γ ≥ C`, either the lift of `γ` is
  `γ` itself, or the boundary column has no row in `(κ, lift γ]`. For `C > 0` this is the root
  interval `[C, bump C degree)` of Phyrion1343/WO-PTO-Lean (`ActualRootInterval`); for `C = 0` the
  target is `0` and the lift is the identity.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}

/-- **The kinds of candidates.** A candidate of a copied column lies in the window `[C, κ]` of
a marker `m` of the source column, or it is a contour cell of `m`: the `copyEdge` of a source
node `u` strictly above `m`, placed at the lifted row `Row.lift C κ (row u)`. -/
theorem candidate_cases
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {c : Cell} (hc : c ∈ d.candidates) :
    ∃ m, ∃ hm : m ∈ d.bucket,
      (c.row = (d.marker_data m hm).current.row ∧
        copyEdge mountain ⟨sourceColumn, m.index⟩ shift rootColumn
          (d.marker_data m hm).current.row = .ok c) ∨
      ((d.marker_data m hm).current.row < c.row ∧ c.row ≤ (d.marker_data m hm).targetCell.row) ∨
      (∃ k u, d.sources[m.index + 1 + k]? = some u ∧ (d.marker_data m hm).current.row < u.row ∧
        c.row = Row.lift (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row
          u.row ∧
        copyEdge mountain ⟨sourceColumn, m.index + 1 + k⟩ shift rootColumn c.row = .ok c) := by
  obtain ⟨m, hm, hcm⟩ := List.mem_flatMap.mp hc
  refine ⟨m, hm, ?_⟩
  let s := d.marker_data m hm
  obtain ⟨copied, path, gap, hCE, hrow, _, hContour, _, hRun, _, _, _, _, hgap⟩ :=
    copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top references (d.bucket.map Ref.index) s.current_at s.upper_at s.upper_left
      s.parent_nodes s.target_at s.reference s.target_lower (rootColumn := rootColumn)
  have hseg := d.segment_run hm
  rw [hRun] at hseg
  have hsegEq : d.segment m = [copied] ++ path ++ gap := (Except.ok.inj hseg).symm
  rw [hsegEq] at hcm
  rcases List.mem_append.mp hcm with h | h
  · rcases List.mem_append.mp h with h | h
    · left
      rw [List.mem_singleton.mp h]
      exact ⟨hrow, hCE⟩
    · right; right
      obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem h
      have hk' : path[k]? = some c := by rw [List.getElem?_eq_getElem hk, hkc]
      have hcopy := contour_cell_copyEdge _ _ _ _ _ hContour k c hk'
      have hrows := contour_rows_eq_lift_of_success d.ambient_valid d.source_column
        d.source_nonzero d.destination.le d.source_top d.source_power (d.bucket.map Ref.index)
        s.targetCell.row s.current_at rfl hContour
      rw [contourSourceCells_eq_take] at hrows
      have hget := congrArg (fun l => l[k]?) hrows
      simp only [List.getElem?_map, hk', Option.map_some] at hget
      generalize hsrc : (List.take (contourExponents (d.bucket.map Ref.index) m.index s.current
        (d.sources.toList.drop (m.index + 1))).length
          (d.sources.toList.drop (m.index + 1)))[k]? = src at hget
      cases src with
      | none => simp at hget
      | some u =>
        simp only [Option.map_some, Option.some.injEq] at hget
        have hu : d.sources[m.index + 1 + k]? = some u := by
          rw [List.getElem?_take] at hsrc
          split_ifs at hsrc
          rw [List.getElem?_drop, Array.getElem?_toList] at hsrc
          exact hsrc
        refine ⟨k, u, hu, ?_, hget, hcopy⟩
        exact d.source_valid.rows_strict _ _ _ _ s.current_at hu (by omega)
  · right; left
    exact ⟨(hgap c h).1, (hgap c h).2.1⟩

end ColumnCopyData

/-- **Lifted rows are not boundary rows.** For a marker row `C` with target `κ` and a row
`γ ≥ C`, either `Row.lift C κ γ = γ`, or every row of the boundary column at or below the lift
is at or below `κ`. -/
theorem lift_cases {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    {y : Nat} {m : Ref} (hbucket : BucketMem p.marked y m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt ambient references cell.row = .ok κ) {γ : Row} (hγ : cell.row ≤ γ) :
    Row.lift cell.row κ γ = γ ∨
      ∀ ρ, RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) ρ →
        ρ ≤ Row.lift cell.row κ γ → ρ ≤ κ := by
  rcases eq_or_lt_of_le (Row.zero_le cell.row) with h0 | hpos
  · left
    have hz : referenceAt ambient references 0 = .ok 0 := by
      rw [state.referenceAt_preserved]
      exact RootRowsInColumn.referenceAt_zero state.boundary_rows state.start_valid hLast state.reference_map
    rw [← h0] at hκ hγ ⊢
    rw [hz] at hκ
    obtain rfl := (Except.ok.inj hκ).symm
    exact Row.lift_identity hγ
  · obtain ⟨nodes, index, lower, hnodes, hlower, hindex, hrow⟩ :=
      p.marker_root_prefix_read hbucket (cellAt_ok_iff.mpr hcell)
    rw [← hrow] at hκ hγ ⊢
    obtain ⟨a⟩ := state.actual_root_interval hLast hnodes hlower hindex (by rw [hrow]; exact hpos)
    have hκt : a.target.row = κ := by
      have h1 := a.ambient_query
      rw [h1] at hκ
      exact Except.ok.inj hκ
    have hlo : lower.row ≤ κ := hκt ▸ a.target_lower
    have hhi : κ < Row.bump lower.row a.degree := hκt ▸ a.target_below
    by_cases hcap : Row.bump lower.row a.degree ≤ γ
    · left
      exact Row.lift_eq_of_ge_cap hlo hhi hcap
    · right
      intro ρ hρ hle
      have hmem := Row.lift_mem_interval hlo hhi hγ (lt_of_not_ge hcap)
      have hρcap : ρ < Row.bump lower.row a.degree := lt_of_le_of_lt hle hmem.2
      obtain ⟨col, hcol, i, c, hc, hcrow⟩ := hρ
      have hX : p.root.column + block * (p.reduced.size - 1 - p.root.column) = start.size - 1 := by
        rw [state.start_size]; omega
      have hXlt : start.size - 1 < start.size := by rw [state.start_size]; omega
      rw [hX, state.start_preserved _ hXlt] at hcol
      have := ActualRootInterval.target_max state a hcol hc (by rw [hcrow]; exact hρcap)
      rw [hcrow, hκt] at this
      exact this

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.candidate_cases
#print axioms WyPto.Mountain.lift_cases
