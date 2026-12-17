import WyPto.Mountain.GapRows
import WyPto.Mountain.CandBand
import WyPto.Mountain.BetaStep

/-!
# Auxiliary facts for `HypCandRows` (notes/41-lean.md §6)

* `band_candRow_iff`: above the target of a marker `m₁`, below a bound `B` on the source indices
  (the next marker, or the end of the column), the candidate rows are the lifts of the source
  nodes strictly between `m₁` and `B` (`gap_candRow_iff` with the last marker included).
* `exists_next_marker`: a marker with a higher marker has a next one.
* `referenceAt_rowIn`: a reference row is a row of the boundary column.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Row

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}

theorem band_candRow_iff
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    (hNP : NoPrematureOne d.sources) {m₁ : Ref} (hm₁ : m₁ ∈ d.bucket) {B : Nat}
    (hnext : ∀ m ∈ d.bucket, m.index ≤ m₁.index ∨ B ≤ m.index)
    {γ : Row} (hlo : (d.marker_data m₁ hm₁).targetCell.row < γ)
    (hB : ∀ si u, d.sources[si]? = some u → B ≤ si → γ < u.row) :
    CandRow d γ ↔ ∃ si u, d.sources[si]? = some u ∧ m₁.index < si ∧ si < B ∧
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
        have hγu := hB _ _ hu (Nat.le_of_not_lt hge)
        have hCu' : (d.marker_data m₁ hm₁).current.row ≤ u.row := by
          rw [← hcur]; exact le_of_lt hCu
        have := lift_ge_source hlow1 hCu'
        rw [← hlift] at this
        exact absurd (lt_of_lt_of_le hγu this) (lt_irrefl _)
    · exfalso
      have h3B : B ≤ m₃.index := by
        rcases hnext m₃ hm₃ with h | h
        · omega
        · exact h
      have hfloor := (d.segment_bounds hm₃).2.2 c hcm
      have := hB _ _ (d.marker_data m₃ hm₃).current_at h3B
      rw [hcr] at hfloor
      exact absurd (lt_of_lt_of_le this hfloor) (lt_irrefl _)
  · rintro ⟨si, u, hu, h1, h2, hγ⟩
    rw [hγ]
    apply candRow_of_contour_source d hNP hm₁ hu h1
    intro mid hmid1 hmid2 hmem
    obtain ⟨m, hm, hmi⟩ := List.mem_map.mp hmem
    rcases hnext m hm with h | h
    · omega
    · omega

/-- A marker below another marker has a next marker. -/
theorem exists_next_marker
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {m₁ : Ref} (h : ∃ m ∈ d.bucket, m₁.index < m.index) :
    ∃ m₂ ∈ d.bucket, m₁.index < m₂.index ∧
      ∀ m ∈ d.bucket, m.index ≤ m₁.index ∨ m₂.index ≤ m.index := by
  classical
  have hex : ∃ n, ∃ m ∈ d.bucket, m₁.index < m.index ∧ m.index = n := by
    obtain ⟨m, hm, hlt⟩ := h
    exact ⟨m.index, m, hm, hlt, rfl⟩
  obtain ⟨m₂, hm₂, hlt₂, hn⟩ := Nat.find_spec hex
  refine ⟨m₂, hm₂, hlt₂, ?_⟩
  intro m hm
  by_contra hc
  push_neg at hc
  have := Nat.find_min hex (show m.index < Nat.find hex by rw [← hn]; exact hc.2)
  exact this ⟨m, hm, hc.1, rfl⟩

end ColumnCopyData

theorem mem_of_below_mapM {A : Mountain} {X : Nat} {bs : List Row} {refs : List Ref}
    (h : bs.mapM (below A X) = .ok refs) {r : Ref} (hr : r ∈ refs) :
    ∃ b ∈ bs, below A X b = .ok r := by
  have hP := below_mapM_pairing h
  clear h
  induction hP with
  | nil => simp at hr
  | @cons b r' bs refs hb _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨b', hb', hb'r⟩ := ih hr
      exact ⟨b', List.mem_cons_of_mem _ hb', hb'r⟩

/-- **A reference row is a row of the boundary column.** -/
theorem referenceAt_rowIn {f : List Nat} {l : Nat} {p : Preparation f l} {A : Mountain}
    {X : Nat} (hRows : RootRowsInColumn p A X) {refs : List Ref}
    (hMap : p.boundaries.mapM (below A X) = .ok refs) {row κ : Row}
    (h : referenceAt A refs row = .ok κ) : RowIn A X κ := by
  obtain ⟨ref, href, cell, hl, _, rfl⟩ := referenceAt_result (hRows.references_valid hMap) h
  obtain ⟨b, _, hb⟩ := mem_of_below_mapM hMap href
  have hcol := below_column hb
  obtain ⟨nodes, hn, hc⟩ := lookup_ok_iff.mp hl
  rw [hcol] at hn
  exact ⟨nodes, hn, ref.index, cell, hc, rfl⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.band_candRow_iff
#print axioms WyPto.Mountain.ColumnCopyData.exists_next_marker
#print axioms WyPto.Mountain.mem_of_below_mapM
#print axioms WyPto.Mountain.referenceAt_rowIn
