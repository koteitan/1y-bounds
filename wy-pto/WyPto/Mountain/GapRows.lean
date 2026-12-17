import WyPto.Mountain.CandWindow
import WyPto.Mountain.BetaCells
import WyPto.Mountain.Exc

/-!
# Candidate rows between two markers (notes/41-lean.md §6, `HypCand` step 7, (R6))

Between the target `κ` of a marker `m₁` and the row of the next marker `m₂` of the source column,
the only candidate cells are the contour cells of `m₁`: the lifts `lift(C₁, κ, row u)` of the
source nodes `u` strictly between `m₁` and `m₂`.

* `exc_lift`: lifting keeps the excess over the root: `exc t (lift root t r) = exc root r`.
* `ColumnCopyData.segment_cases`: the three kinds of cells of one segment.
* `ColumnCopyData.candRow_of_contour_source`: every source node strictly between a marker and the
  next marker gives a candidate row, its lift.
* `ColumnCopyData.gap_candRow_iff`: the candidate rows in `(κ, C₂)` are exactly these lifts.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Row

/-- Lifting keeps the excess over the root. -/
theorem exc_lift {root t r : Row} (hr : root ≤ r) : exc t (lift root t r) = exc root r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  have hJ : jump t (lift root t r) = jump root r := by
    have := jump_lift (t := t) (le_refl root) hr
    rwa [lift_at_root] at this
  have hpos : 0 < jump root r := Nat.pos_of_ne_zero (fun h => ne_of_lt hlt (jump_eq_zero.mp h))
  unfold exc
  rw [hJ]
  have htop : coeff (lift root t r) (jump root r - 1) =
      coeff t (jump root r - 1) + (coeff r (jump root r - 1) - coeff root (jump root r - 1)) :=
    coeff_lift_at_or_above hr (by omega)
  have hsum : ∑ i ∈ Finset.range (jump root r - 1), coeff (lift root t r) i =
      ∑ i ∈ Finset.range (jump root r - 1), coeff r i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact coeff_lift_low hr (by simp at hi; omega)
  rw [htop, hsum]
  omega

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}

/-- The three kinds of cells of the segment of one marker. -/
theorem segment_cases
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {c : Cell} (hcm : c ∈ d.segment m) :
    (c.row = (d.marker_data m hm).current.row ∧
      copyEdge mountain ⟨sourceColumn, m.index⟩ shift rootColumn
        (d.marker_data m hm).current.row = .ok c) ∨
    ((d.marker_data m hm).current.row < c.row ∧ c.row ≤ (d.marker_data m hm).targetCell.row) ∨
    (∃ k u, d.sources[m.index + 1 + k]? = some u ∧ (d.marker_data m hm).current.row < u.row ∧
      c.row = Row.lift (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row
        u.row ∧
      copyEdge mountain ⟨sourceColumn, m.index + 1 + k⟩ shift rootColumn c.row = .ok c) := by
  have hc : c ∈ d.candidates := List.mem_flatMap.mpr ⟨m, hm, hcm⟩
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

/-- Every source node strictly between a marker and the next marker gives a candidate row, its
lift by the marker window. -/
theorem candRow_of_contour_source
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    (hNP : NoPrematureOne d.sources) {m : Ref} (hm : m ∈ d.bucket) {si : Nat} {u : Cell}
    (hu : d.sources[si]? = some u) (hlt : m.index < si)
    (hnb : ∀ mid, m.index < mid → mid ≤ si → mid ∉ d.bucket.map Ref.index) :
    CandRow d (Row.lift (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row
      u.row) := by
  let s := d.marker_data m hm
  obtain ⟨copied, path, gap, _, _, _, hContour, _, hRun, _, _, _, _, _⟩ :=
    copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top references (d.bucket.map Ref.index) s.current_at s.upper_at s.upper_left
      s.parent_nodes s.target_at s.reference s.target_lower (rootColumn := rootColumn)
  have hseg := d.segment_run hm
  rw [hRun] at hseg
  have hsegEq : d.segment m = [copied] ++ path ++ gap := (Except.ok.inj hseg).symm
  have hmem := mem_contourSourceCells_of_no_between hNP (d.bucket.map Ref.index) s.current_at hu
    hlt hnb rfl
  have hrows := contour_rows_eq_lift_of_success d.ambient_valid d.source_column
    d.source_nonzero d.destination.le d.source_top d.source_power (d.bucket.map Ref.index)
    s.targetCell.row s.current_at rfl hContour
  have hin : Row.lift s.current.row s.targetCell.row u.row ∈ path.map Cell.row := by
    rw [hrows]; exact List.mem_map.mpr ⟨u, hmem, rfl⟩
  obtain ⟨c, hc, hcr⟩ := List.mem_map.mp hin
  refine ⟨c, List.mem_flatMap.mpr ⟨m, hm, ?_⟩, hcr⟩
  rw [hsegEq]
  exact List.mem_append_left _ (List.mem_append_right _ hc)

/-- Markers with the same index have the same current cell and target. -/
theorem marker_data_eq_of_index
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m m' : Ref} (hm : m ∈ d.bucket) (hm' : m' ∈ d.bucket) (he : m.index = m'.index) :
    (d.marker_data m hm).current = (d.marker_data m' hm').current ∧
      (d.marker_data m hm).targetCell.row = (d.marker_data m' hm').targetCell.row := by
  have h1 := (d.marker_data m hm).current_at
  have h2 : d.sources[m.index]? = some (d.marker_data m' hm').current := by
    rw [he]; exact (d.marker_data m' hm').current_at
  have hc := Option.some.inj (h1.symm.trans h2)
  refine ⟨hc, ?_⟩
  have r1 := (d.marker_data m hm).reference
  have r2 := (d.marker_data m' hm').reference
  rw [hc, r2] at r1
  exact (Except.ok.inj r1).symm

/-- **Candidate rows between two consecutive markers.** If no marker index lies strictly between
`m₁` and `m₂`, the candidate rows strictly between the target `κ` of `m₁` and the row of `m₂` are
exactly the lifts of the source nodes strictly between `m₁` and `m₂`. -/
theorem gap_candRow_iff
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    (hNP : NoPrematureOne d.sources) {m₁ m₂ : Ref} (hm₁ : m₁ ∈ d.bucket) (hm₂ : m₂ ∈ d.bucket)
    (h12 : m₁.index < m₂.index)
    (hnext : ∀ m ∈ d.bucket, m.index ≤ m₁.index ∨ m₂.index ≤ m.index)
    {γ : Row} (hlo : (d.marker_data m₁ hm₁).targetCell.row < γ)
    (hhi : γ < (d.marker_data m₂ hm₂).current.row) :
    CandRow d γ ↔ ∃ si u, d.sources[si]? = some u ∧ m₁.index < si ∧ si < m₂.index ∧
      γ = Row.lift (d.marker_data m₁ hm₁).current.row (d.marker_data m₁ hm₁).targetCell.row
        u.row := by
  have hlow1 := (d.marker_data m₁ hm₁).target_lower
  constructor
  · rintro ⟨c, hc, hcr⟩
    obtain ⟨m₃, hm₃, hcm⟩ := List.mem_flatMap.mp hc
    rcases Nat.lt_trichotomy m₃.index m₁.index with h31 | h31 | h31
    · exfalso
      have := d.segment_lt_marker hm₃ hm₁ h31 c hcm
      rw [hcr] at this
      exact absurd (lt_trans (lt_of_lt_of_le this hlow1) hlo) (lt_irrefl _)
    · obtain ⟨hcur, htgt⟩ := marker_data_eq_of_index d hm₃ hm₁ h31
      rcases segment_cases d hm₃ hcm with ⟨hE, _⟩ | ⟨_, hF⟩ | ⟨k, u, hu, hCu, hlift, _⟩
      · exfalso
        rw [hcr, hcur] at hE
        rw [hE] at hlo
        exact absurd (lt_of_le_of_lt hlow1 hlo) (lt_irrefl _)
      · exfalso
        rw [hcr, htgt] at hF
        exact absurd (lt_of_lt_of_le hlo hF) (lt_irrefl _)
      · rw [hcur, htgt, hcr] at hlift
        rw [h31] at hu
        refine ⟨m₁.index + 1 + k, u, hu, by omega, ?_, hlift⟩
        by_contra hge
        have hrow2 : (d.marker_data m₂ hm₂).current.row ≤ u.row := by
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with he | hlt
          · rw [← he] at hu
            rw [(d.marker_data m₂ hm₂).current_at] at hu
            rw [Option.some.inj hu]
          · exact le_of_lt (d.source_valid.rows_strict _ _ _ _ (d.marker_data m₂ hm₂).current_at
              hu hlt)
        have hCu' : (d.marker_data m₁ hm₁).current.row ≤ u.row := by
          rw [← hcur]; exact le_of_lt hCu
        have := lift_ge_source hlow1 hCu'
        rw [← hlift] at this
        exact absurd (lt_of_lt_of_le hhi (le_trans hrow2 this)) (lt_irrefl _)
    · exfalso
      have h32 : m₂.index ≤ m₃.index := by
        rcases hnext m₃ hm₃ with h | h
        · omega
        · exact h
      have hfloor := (d.segment_bounds hm₃).2.2 c hcm
      have hrow : (d.marker_data m₂ hm₂).current.row ≤ (d.marker_data m₃ hm₃).current.row := by
        rcases eq_or_lt_of_le h32 with he | hlt
        · rw [(marker_data_eq_of_index d hm₂ hm₃ he).1]
        · exact le_of_lt (d.source_valid.rows_strict _ _ _ _ (d.marker_data m₂ hm₂).current_at
            (d.marker_data m₃ hm₃).current_at hlt)
      rw [hcr] at hfloor
      exact absurd (lt_of_lt_of_le hhi (le_trans hrow hfloor)) (lt_irrefl _)
  · rintro ⟨si, u, hu, h1, h2, hγ⟩
    rw [hγ]
    apply candRow_of_contour_source d hNP hm₁ hu h1
    intro mid hmid1 hmid2 hmem
    obtain ⟨m, hm, hmi⟩ := List.mem_map.mp hmem
    rcases hnext m hm with h | h
    · omega
    · omega

end ColumnCopyData

end WyPto.Mountain

#print axioms WyPto.Mountain.exc_lift
#print axioms WyPto.Mountain.ColumnCopyData.segment_cases
#print axioms WyPto.Mountain.ColumnCopyData.candRow_of_contour_source
#print axioms WyPto.Mountain.ColumnCopyData.gap_candRow_iff
