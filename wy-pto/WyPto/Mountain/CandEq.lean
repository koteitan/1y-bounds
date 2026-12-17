import WyPto.Mountain.CandWindow
import WyPto.Mountain.SegFill

/-!
# Equal candidates from equal rows and equal left references (notes/41-lean.md §6, `HypCand`)

Every candidate cell has value `0` (`candidate_value`). So two copy data have the same candidate
cells as soon as they have the same candidate rows and any two candidates with the same row have
the same left reference (`candidates_iff_of`). This splits `HypCand` into a statement about rows
(steps 7–8) and a statement about left references.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}

/-- Every candidate cell has value `0`. -/
theorem candidate_value
    (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)
    {c : Cell} (hc : c ∈ d.candidates) : c.value = 0 := by
  obtain ⟨m, hm, hcm⟩ := List.mem_flatMap.mp hc
  let s := d.marker_data m hm
  obtain ⟨copied, path, gap, _, _, hval, _, _, hRun, _, _, hCP, _, hgap⟩ :=
    copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top references (d.bucket.map Ref.index) s.current_at s.upper_at s.upper_left
      s.parent_nodes s.target_at s.reference s.target_lower (rootColumn := rootColumn)
  have hseg := d.segment_run hm
  rw [hRun] at hseg
  have hsegEq : d.segment m = [copied] ++ path ++ gap := (Except.ok.inj hseg).symm
  rw [hsegEq] at hcm
  rcases List.mem_append.mp hcm with h | h
  · rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton.mp h]; exact hval
    · exact (hCP c h).1
  · exact (hgap c h).2.2.1

end ColumnCopyData

/-- **Equal rows and equal left references give equal candidates.** -/
theorem candidates_iff_of {mountain : Mountain} {marked marked' : Array (List Ref)}
    {references references' : List Ref} {sc sc' sh sh' rc rc' : Nat}
    (dS : ColumnCopyData mountain marked references sc sh rc)
    (dW : ColumnCopyData mountain marked' references' sc' sh' rc')
    (hrows : ∀ γ, CandRow dW γ ↔ CandRow dS γ)
    (hleft : ∀ cW ∈ dW.candidates, ∀ cS ∈ dS.candidates, cW.row = cS.row → cW.left = cS.left) :
    ∀ cell, cell ∈ dW.candidates ↔ cell ∈ dS.candidates := by
  intro cell
  constructor
  · intro hW
    obtain ⟨cS, hS, hrow⟩ := (hrows cell.row).mp ⟨cell, hW, rfl⟩
    have hl := hleft cell hW cS hS hrow.symm
    have hv1 := ColumnCopyData.candidate_value dW hW
    have hv2 := ColumnCopyData.candidate_value dS hS
    have he : cell = cS := by
      cases cell; cases cS
      simp only at hrow hl hv1 hv2
      rw [hrow, hl, hv1, hv2]
    rw [he]; exact hS
  · intro hS
    obtain ⟨cW, hW, hrow⟩ := (hrows cell.row).mpr ⟨cell, hS, rfl⟩
    have hl := hleft cW hW cell hS hrow
    have hv1 := ColumnCopyData.candidate_value dW hW
    have hv2 := ColumnCopyData.candidate_value dS hS
    have he : cW = cell := by
      cases cell; cases cW
      simp only at hrow hl hv1 hv2
      rw [hrow, hl, hv1, hv2]
    rw [← he]; exact hW

end WyPto.Mountain

#print axioms WyPto.Mountain.ColumnCopyData.candidate_value
#print axioms WyPto.Mountain.candidates_iff_of
