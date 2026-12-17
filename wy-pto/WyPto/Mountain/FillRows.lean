import OrdinalPTO
import WyPto.Mountain.Exc

/-!
# Rows of a copied column inside one marker window (notes/11-ss.md, Lemma 10.20 (b))

For one column copy (`ColumnCopyData`, Phyrion1343/WO-PTO-Lean) and one marker `m` of the source
column, with row `C` and target row `κ` (the `referenceAt` row), the rows of the copied column
in the window `[C, κ]` are `C` and the rows produced by `fill`: the ladders of the parent column
`col P(m) + shift` between its consecutive rows in `[C, κ)`.

* `copyColumn_row_mem`: the rows of the copied column are the candidate rows.
* `segment_parts`: a segment is the copied marker, the contour (rows above `κ`) and the gap
  (`fill`, rows in `(C, κ]`).
* `candidates_row_window`: inside `[C, κ]` only the segment of `m` contributes.
* `fillCells_row_mem`: the rows of `fillCells` are the ladders over the eligible parent rows.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The rows of one fill chunk. -/
theorem fillChunk_rows (nodes : Column) (column : Nat) (low high : Row) (i : Nat) :
    (fillChunk nodes column low high i).map Cell.row =
      if low ≤ (nodes[i]?.getD phantom).row ∧ (nodes[i]?.getD phantom).row < high then
        Row.fillLadder (nodes[i]?.getD phantom).row (nodes[i + 1]?.getD phantom).row
      else [] := by
  simp only [fillChunk]
  split_ifs <;> simp [List.map_map, Function.comp_def]

/-- The rows of `fillCells`: the ladders from each eligible parent row to the next row. -/
theorem fillCells_row_mem {nodes : Column} {column : Nat} {low high ρ : Row} :
    ρ ∈ (fillCells nodes column low high).map Cell.row ↔
      ∃ i, i < nodes.size ∧ low ≤ (nodes[i]?.getD phantom).row ∧
        (nodes[i]?.getD phantom).row < high ∧
        ∃ e, e < Row.jump (nodes[i]?.getD phantom).row (nodes[i + 1]?.getD phantom).row ∧
          ρ = Row.bump (nodes[i]?.getD phantom).row e := by
  unfold fillCells
  rw [List.map_flatMap]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hmem⟩
    rw [fillChunk_rows] at hmem
    split at hmem
    · rename_i hc
      obtain ⟨e, he, hρ⟩ := Row.mem_fillLadder.mp hmem
      exact ⟨i, hi, hc.1, hc.2, e, he, hρ.symm⟩
    · simp at hmem
  · rintro ⟨i, hi, hlo, hhi, e, he, hρ⟩
    refine ⟨i, hi, ?_⟩
    rw [fillChunk_rows, if_pos ⟨hlo, hhi⟩]
    exact Row.mem_fillLadder.mpr ⟨e, he, hρ.symm⟩

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}
  (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)

/-- The rows of the copied column are the candidate rows. -/
theorem copyColumn_row_mem {column : Column}
    (h : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    (ρ : Row) : ρ ∈ column.toList.map Cell.row ↔ ρ ∈ d.candidates.map Cell.row := by
  obtain ⟨col', hRun, hShape, _⟩ := d.finish_input.finish
  rw [d.copyColumn_eq_finish, hRun] at h
  have he : col' = column := Except.ok.inj h
  subst he
  rw [← hShape.1]
  exact ((finishSort_perm _).map Cell.row).mem_iff

/-- A segment is the copied marker (row `C`), the contour (rows above the target `κ`) and the
gap produced by `fill` (rows in `(C, κ]`). -/
theorem segment_parts {m : Ref} (hm : m ∈ d.bucket) :
    ∃ copied upperPath gap, d.segment m = [copied] ++ upperPath ++ gap ∧
      copied.row = (d.marker_data m hm).current.row ∧
      fill mountain ⟨sourceColumn, m.index + 1⟩ shift (d.marker_data m hm).current.row
        (d.marker_data m hm).targetCell.row = .ok gap ∧
      (∀ cell ∈ upperPath, (d.marker_data m hm).targetCell.row < cell.row) ∧
      (∀ cell ∈ gap, (d.marker_data m hm).current.row < cell.row ∧
        cell.row ≤ (d.marker_data m hm).targetCell.row) := by
  let s := d.marker_data m hm
  obtain ⟨copied, path, gap, _, hrow, _, _, hfill, hRun, _, hpair, _, _, hgap⟩ :=
    copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top references (d.bucket.map Ref.index) s.current_at s.upper_at s.upper_left
      s.parent_nodes s.target_at s.reference s.target_lower (rootColumn := rootColumn)
  have hseg := d.segment_run hm
  rw [hRun] at hseg
  refine ⟨copied, path, gap, (Except.ok.inj hseg).symm, hrow, hfill, ?_, ?_⟩
  · intro cell hc
    exact List.rel_of_pairwise_cons hpair (List.mem_map.mpr ⟨cell, hc, rfl⟩)
  · intro cell hc
    exact ⟨(hgap cell hc).1, (hgap cell hc).2.1⟩

/-- Inside the window `[C, κ]` of a marker `m`, the candidate rows are the rows of the segment
of `m`: lower markers stay below `C` and higher markers start above `κ`. -/
theorem candidates_row_window {m : Ref} (hm : m ∈ d.bucket) {ρ : Row}
    (h1 : (d.marker_data m hm).current.row ≤ ρ) (h2 : ρ ≤ (d.marker_data m hm).targetCell.row) :
    ρ ∈ d.candidates.map Cell.row ↔ ρ ∈ (d.segment m).map Cell.row := by
  constructor
  · intro hρ
    obtain ⟨cell, hcell, hrow⟩ := List.mem_map.mp hρ
    obtain ⟨m', hm', hcm'⟩ := List.mem_flatMap.mp hcell
    rcases Nat.lt_trichotomy m'.index m.index with hlt | heq | hgt
    · have := d.segment_lt_marker hm' hm hlt cell hcm'
      rw [hrow] at this
      exact absurd (lt_of_lt_of_le this h1) (lt_irrefl _)
    · have hcol : m'.column = m.column :=
        (d.marker_columns m' hm').trans (d.marker_columns m hm).symm
      have hmm : m' = m := by
        rcases m' with ⟨c', i'⟩
        rcases m with ⟨c, i⟩
        simp only at hcol heq
        subst hcol
        subst heq
        rfl
      subst hmm
      exact List.mem_map.mpr ⟨cell, hcm', hrow⟩
    · obtain ⟨scale, hκ, hcap⟩ := d.reference_caps m hm m' hm' hgt
      have hlow := (d.segment_bounds hm').2.2 cell hcm'
      rw [hrow] at hlow
      exact absurd (lt_of_le_of_lt (le_trans hlow h2) (lt_of_lt_of_le hκ hcap)) (lt_irrefl _)
  · intro hρ
    obtain ⟨cell, hcell, hrow⟩ := List.mem_map.mp hρ
    exact List.mem_map.mpr ⟨cell, List.mem_flatMap.mpr ⟨m, hm, hcell⟩, hrow⟩

/-- Inside the window `[C, κ]` of a marker `m`, a row of the copied column is `C` or a row of
the gap produced by `fill`. -/
theorem copyColumn_row_window {m : Ref} (hm : m ∈ d.bucket) {column : Column}
    (h : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    {gap : List Cell}
    (hfill : fill mountain ⟨sourceColumn, m.index + 1⟩ shift (d.marker_data m hm).current.row
      (d.marker_data m hm).targetCell.row = .ok gap)
    {ρ : Row} (h1 : (d.marker_data m hm).current.row ≤ ρ)
    (h2 : ρ ≤ (d.marker_data m hm).targetCell.row) :
    ρ ∈ column.toList.map Cell.row ↔
      (ρ = (d.marker_data m hm).current.row ∨ ρ ∈ gap.map Cell.row) := by
  rw [copyColumn_row_mem d h, candidates_row_window d hm h1 h2]
  obtain ⟨copied, upperPath, gap', hseg, hrow, hfill', hup, _⟩ := segment_parts d hm
  have hg : gap' = gap := Except.ok.inj (hfill'.symm.trans hfill)
  subst hg
  rw [hseg]
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ((hc | hu) | hg)
    · exact Or.inl (hc.trans hrow)
    · obtain ⟨cell, hcell, hcr⟩ := List.mem_map.mp hu
      have := hup cell hcell
      rw [hcr] at this
      exact absurd (lt_of_le_of_lt h2 this) (lt_irrefl _)
    · exact Or.inr hg
  · rintro (hc | hg)
    · exact Or.inl (Or.inl (hc.trans hrow.symm))
    · exact Or.inr hg

/-- Inside the window `[C, κ]` of a marker `m`, the rows of the copied column are `C` and the
ladders `r i → r (i + 1)` of the parent column `col P(m) + shift` (rows `r i`) over the parent
rows `C ≤ r i < κ`. -/
theorem copyColumn_row_window_ladders {m : Ref} (hm : m ∈ d.bucket) {column : Column}
    (h : copyColumn mountain marked references sourceColumn shift rootColumn = .ok column)
    {ρ : Row} (h1 : (d.marker_data m hm).current.row ≤ ρ)
    (h2 : ρ ≤ (d.marker_data m hm).targetCell.row) :
    ρ ∈ column.toList.map Cell.row ↔
      (ρ = (d.marker_data m hm).current.row ∨
        ∃ i, i < (d.marker_data m hm).parentNodes.size ∧
          (d.marker_data m hm).current.row ≤ ((d.marker_data m hm).parentNodes[i]?.getD phantom).row ∧
          ((d.marker_data m hm).parentNodes[i]?.getD phantom).row <
            (d.marker_data m hm).targetCell.row ∧
          ∃ e, e < Row.jump ((d.marker_data m hm).parentNodes[i]?.getD phantom).row
              ((d.marker_data m hm).parentNodes[i + 1]?.getD phantom).row ∧
            ρ = Row.bump ((d.marker_data m hm).parentNodes[i]?.getD phantom).row e) := by
  let s := d.marker_data m hm
  obtain ⟨hc, hSourcesEq⟩ := Array.getElem?_eq_some_iff.mp d.source_column
  have hSourceValid : ColumnValid mountain sourceColumn d.sources := by
    rw [← hSourcesEq]
    exact d.ambient_valid sourceColumn hc
  have hParentLeft : s.sourceParent.column < sourceColumn :=
    (hSourceValid.stored_valid _ _ _ s.upper_at s.upper_left).1
  obtain ⟨hp, hParentEq⟩ := Array.getElem?_eq_some_iff.mp s.parent_nodes
  have hParentValid : ColumnValid mountain (s.sourceParent.column + shift) s.parentNodes := by
    rw [← hParentEq]
    exact d.ambient_valid _ hp
  have hUpperRead : lookup mountain ⟨sourceColumn, m.index + 1⟩ = .ok s.upper :=
    lookup_ok_iff.mpr ⟨d.sources, d.source_column, s.upper_at⟩
  obtain ⟨gap, hFill, hGapEq, _, _⟩ :=
    fill_spec_of_valid_column hUpperRead s.upper_left s.parent_nodes hParentValid s.target_at
      hParentLeft (low := s.current.row)
  rw [copyColumn_row_window d hm h hFill h1 h2, hGapEq, fillCells_row_mem]

end ColumnCopyData

/-- **(G), one generation, inside a window** (11-ss Lemma 10.20 (b)). Let `r` be the rows of
the parent column (strictly increasing below `n`, each a bump of the one below), `C = r lo`, and
let `new` be the rows of the copied column, given inside `[C, κ]` as `C` and the ladders over
the parent rows in `[C, κ)`. If on the base interval `[r a, r b] ⊆ [C, κ]` the parent rows of
`[r a, r b)` are exactly the rows of excess at most `g` over `r a`, then the rows of `new` in
`[r a, r b]` are exactly the rows of excess at most `g + 1` over `r a`. -/
theorem window_level_step (r : Nat → Row) (new : Row → Prop) {n lo a b g : Nat} {C κ : Row}
    (hmono : ∀ i j, i < j → j < n → r i < r j)
    (hstep : ∀ i, i + 1 < n → ∃ d, r (i + 1) = Row.bump (r i) d)
    (hnew : ∀ ρ, C ≤ ρ → ρ ≤ κ → (new ρ ↔ (ρ = C ∨ ∃ i, i < n ∧ C ≤ r i ∧ r i < κ ∧
      ∃ e, e < Row.jump (r i) (r (i + 1)) ∧ ρ = Row.bump (r i) e)))
    (hC : r lo = C) (hlo : lo ≤ a) (hab : a < b) (hbn : b < n) (hbκ : r b ≤ κ)
    (hlev : ∀ i, a ≤ i → i < b → exc (r a) (r i) ≤ g)
    (hfull : ∀ γ, r a ≤ γ → γ < r b → exc (r a) γ ≤ g → ∃ i, a ≤ i ∧ i < b ∧ r i = γ)
    (γ : Row) (hγ1 : r a ≤ γ) (hγ2 : γ ≤ r b) :
    new γ ↔ exc (r a) γ ≤ g + 1 := by
  have hle : ∀ i j, i ≤ j → j < n → r i ≤ r j := by
    intro i j h1 h2
    rcases eq_or_lt_of_le h1 with heq | h
    · rw [heq]
    · exact le_of_lt (hmono i j h h2)
  have hCa : C ≤ r a := hC ▸ hle lo a hlo (by omega)
  have hlad := ladders_iff_exc_le_succ r hab (fun i j _ hij hjb => hmono i j hij (by omega))
    (fun i _ hib => hstep i (by omega)) hlev hfull γ
  rw [hnew γ (le_trans hCa hγ1) (le_trans hγ2 hbκ)]
  rcases eq_or_lt_of_le hγ1 with heq | hlt
  · -- `γ = r a`: excess `0`, and `r a` is `C` or the top of the ladder below it
    subst heq
    simp only [exc_self, Nat.zero_le, iff_true]
    rcases eq_or_lt_of_le hCa with hCeq | hClt
    · exact Or.inl hCeq.symm
    · right
      have hlo_a : lo < a := by
        rcases eq_or_lt_of_le hlo with h | h
        · subst h
          exact absurd (hC ▸ hClt) (lt_irrefl _)
        · exact h
      obtain ⟨dd, hdd⟩ := hstep (a - 1) (by omega)
      have ha1 : a - 1 + 1 = a := by omega
      rw [ha1] at hdd
      refine ⟨a - 1, by omega, hC ▸ hle lo (a - 1) (by omega) (by omega),
        lt_of_lt_of_le (hmono (a - 1) a (by omega) (by omega)) (le_trans (hle a b (le_of_lt hab) hbn) hbκ),
        dd, ?_, ?_⟩
      · rw [ha1, hdd, jump_bump]
        omega
      · exact hdd
  · have hlad' : exc (r a) γ ≤ g + 1 ↔
        (∃ i, a ≤ i ∧ i < b ∧ ∃ d, d < Row.jump (r i) (r (i + 1)) ∧ γ = Row.bump (r i) d) :=
      ⟨fun h => hlad.mpr ⟨hlt, hγ2, h⟩, fun h => (hlad.mp h).2.2⟩
    rw [hlad']
    constructor
    · rintro (hγC | ⟨i, hin, hCi, hiκ, e, he, hγe⟩)
      · exact absurd (hγC ▸ lt_of_le_of_lt hCa hlt) (lt_irrefl _)
      · have hi1 : i + 1 < n := by
          by_contra hn'
          have hγb : r i < γ := hγe ▸ Row.lt_bump _ _
          have := hle b i (by omega) hin
          exact absurd (lt_of_le_of_lt this hγb) (not_lt.mpr hγ2)
        have hii1 : r i < r (i + 1) := hmono i (i + 1) (Nat.lt_succ_self i) hi1
        have hγle : γ ≤ r (i + 1) := hγe ▸ (bump_le_iff_lt_jump hii1).mpr he
        have hγgt : r i < γ := hγe ▸ Row.lt_bump _ _
        refine ⟨i, ?_, ?_, e, he, hγe⟩
        · by_contra hai
          have : r (i + 1) ≤ r a := hle (i + 1) a (by omega) (by omega)
          exact absurd (lt_of_le_of_lt (le_trans hγle this) hlt) (lt_irrefl _)
        · by_contra hib
          have : r b ≤ r i := hle b i (by omega) hin
          exact absurd (lt_of_le_of_lt (le_trans hγ2 this) hγgt) (lt_irrefl _)
    · rintro ⟨i, hai, hib, e, he, hγe⟩
      exact Or.inr ⟨i, by omega, le_trans hCa (hle a i hai (by omega)),
        lt_of_lt_of_le (hmono i b hib hbn) hbκ, e, he, hγe⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.copyColumn_row_mem
#print axioms WyPto.Mountain.ColumnCopyData.candidates_row_window
#print axioms WyPto.Mountain.ColumnCopyData.copyColumn_row_window
#print axioms WyPto.Mountain.fillCells_row_mem
#print axioms WyPto.Mountain.ColumnCopyData.copyColumn_row_window_ladders
#print axioms WyPto.Mountain.window_level_step
