import WyPto.Mountain.SegFill

/-!
# Candidates by marker bands (notes/41-lean.md §6, `HypCand`, left references)

Every row `γ` lies in the band `[C, C⁺)` of exactly one marker `m` of the source column
(`exists_band`; the lowest marker is the phantom, row `0`). A candidate with row in the band of
`m` is the copy of `m` (row `C`), a fill cell over the parent column (rows in `(C, κ]`), or the
copy of a source node `u` above `m` at the row `lift(C, κ, row u) > κ` (`cand_cases`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}

/-- **Every row lies in the band of a marker.** -/
theorem exists_band
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn) (γ : Row) :
    ∃ m, ∃ hm : m ∈ d.bucket, (d.marker_data m hm).current.row ≤ γ ∧
      ∀ m' (hm' : m' ∈ d.bucket), m.index < m'.index →
        γ < (d.marker_data m' hm').current.row := by
  have hph := d.phantom_marker
  have hrow0 : (d.marker_data _ hph).current.row ≤ γ := by
    have h1 := (d.marker_data _ hph).current_at
    have h2 := d.source_valid.phantom
    simp only at h1
    rw [h1] at h2
    rw [Option.some.inj h2]
    exact Row.zero_le γ
  suffices H : ∀ n m (hm : m ∈ d.bucket), d.sources.size - m.index = n →
      (d.marker_data m hm).current.row ≤ γ →
      ∃ m, ∃ hm : m ∈ d.bucket, (d.marker_data m hm).current.row ≤ γ ∧
        ∀ m' (hm' : m' ∈ d.bucket), m.index < m'.index →
          γ < (d.marker_data m' hm').current.row from H _ _ hph rfl hrow0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm hn hle
    by_cases hall : ∀ m' (hm' : m' ∈ d.bucket), m.index < m'.index →
        γ < (d.marker_data m' hm').current.row
    · exact ⟨m, hm, hle, hall⟩
    · push_neg at hall
      obtain ⟨m', hm', hlt, hle'⟩ := hall
      have hsz := (Array.getElem?_eq_some_iff.mp (d.marker_data m' hm').current_at).1
      exact ih _ (by omega) m' hm' rfl hle'

/-- **The three kinds of candidates in the band of a marker.** -/
theorem cand_cases
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {c : Cell} (hc : c ∈ d.candidates)
    (hlo : (d.marker_data m hm).current.row ≤ c.row)
    (hhi : ∀ m' (hm' : m' ∈ d.bucket), m.index < m'.index →
      c.row < (d.marker_data m' hm').current.row) :
    (c.row = (d.marker_data m hm).current.row ∧
      copyEdge mountain ⟨sourceColumn, m.index⟩ shift rootColumn
        (d.marker_data m hm).current.row = .ok c) ∨
    ((d.marker_data m hm).current.row < c.row ∧ c.row ≤ (d.marker_data m hm).targetCell.row ∧
      c ∈ fillCells (d.marker_data m hm).parentNodes
        ((d.marker_data m hm).sourceParent.column + shift) (d.marker_data m hm).current.row
        (d.marker_data m hm).targetCell.row) ∨
    (∃ k u, d.sources[m.index + 1 + k]? = some u ∧ (d.marker_data m hm).current.row < u.row ∧
      (d.marker_data m hm).targetCell.row < c.row ∧
      c.row = Row.lift (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row
        u.row ∧
      copyEdge mountain ⟨sourceColumn, m.index + 1 + k⟩ shift rootColumn c.row = .ok c) := by
  obtain ⟨m₃, hm₃, hcm⟩ := List.mem_flatMap.mp hc
  have he := segment_marker_of_row d hm hm₃ hcm hlo hhi
  subst he
  rcases segment_cases d hm hcm with h | ⟨h1, h2⟩ | ⟨k, u, hu, hCu, hlift, hce⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, h2, segment_gap d hm hcm h1 h2⟩)
  · refine Or.inr (Or.inr ⟨k, u, hu, hCu, ?_, hlift, hce⟩)
    rw [hlift]
    have := Row.lift_strictMono (t := (d.marker_data m₃ hm).targetCell.row) (le_refl _) hCu
    rwa [Row.lift_at_root] at this

end ColumnCopyData

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.exists_band
#print axioms WyPto.Mountain.ColumnCopyData.cand_cases
