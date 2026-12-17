import OmegaY.Expansion.ActualLowEffectiveCandidate

/-!
# The candidate of the copy of a column top (no father)

Phyrion's `candidate_eq_raised_of_upper` (ActualLowEffectiveCandidate.lean) identifies the actual
candidate of a raised nonmarker copy with the effective copy of the source candidate. It uses the
source's numerical parent only to get that the source is real, that the source and its candidate
lie right of the root column, and that the candidate is not a marker. Here these are inputs, so the
statement also covers a column top `m` (value `1`, no father).

Adapted from Phyrion, WO-PTO-Lean, OmegaY/Expansion/ActualLowEffectiveCandidate.lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b (Apache-2.0).
Changes: the parent hypotheses are replaced by the facts they were used for.
-/

namespace OmegaY.Expansion

open Canonical Geometry

namespace EffectiveCopyOccurrence

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start : Mountain} {references : List Ref}
  {source : (Frame.ofMountain p.reduced).Node} {result : Mountain}
  (copy : EffectiveCopyOccurrence p block start references source result)

theorem candidate_eq_raised_top (hLast : 1 < last) (hValid : MountainValid result)
    (hUnmarked : source.2.val ∉ (p.marked[source.1.val]?.getD []).map Ref.index)
    {candidate candidateUpper : (Frame.ofMountain p.reduced).Node}
    (candidateCopy : EffectiveCopyOccurrence p block start references candidate result)
    (hSourceReal : Frame.Real source)
    (hCandidate : (Frame.ofMountain p.reduced).Q source = some candidate)
    (hCandidateRight : p.root.column < candidate.1.val)
    (hSourceRight : p.root.column < source.1.val)
    (hCandidateUnmarked : candidate.2.val ∉ (p.marked[candidate.1.val]?.getD []).map Ref.index)
    (hCandidateUpper : (Frame.ofMountain p.reduced).upper candidate = some candidateUpper)
    (hRaised : (Frame.ofMountain p.reduced).height source < copy.read.outputCell.row) :
    ∃ actualSource actualCandidate : (Frame.ofMountain result).Node,
      Frame.ref actualSource = copy.outputRef ∧
      Frame.ref actualCandidate = candidateCopy.outputRef ∧
      (Frame.ofMountain result).Q actualSource = some actualCandidate ∧
      nextCandidate result copy.outputRef = .ok candidateCopy.outputRef := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hNormal := build_normal_of_success p.reduced_build
  have hCandidateReal := Frame.Q_real hNormal.toOrdered hSourceReal hCandidate
  obtain ⟨index, a, hSourceInside, hCandidateInside⟩ :=
    copy.raised_candidate_interval hLast hUnmarked hCandidate hRaised
  have hSourceRow := copy.interval_row a hSourceInside hSourceRight
  have hCandidateRow := candidateCopy.interval_row a hCandidateInside hCandidateRight
  obtain ⟨candidateParent, hCandidateParent, _, _, _⟩ :=
    hNormal.upper_step candidate candidateUpper hCandidateReal hCandidateUpper
  have hRootCandidate : (copy.data.marker_data copy.read.marker copy.read.marker_mem).current.row ≤
      F.height candidate := by simpa only [a.root_row] using hCandidateInside.2.1
  have hRootSource : (copy.data.marker_data copy.read.marker copy.read.marker_mem).current.row ≤
      F.height source := by simpa only [a.root_row] using hSourceInside.2.1
  obtain ⟨upperCell, hUpperRead, hUpperRow⟩ := candidateCopy.upper_read_of_lower_lift
    hLast hCandidateUnmarked hCandidateParent hCandidateUpper hRootCandidate hCandidateRow
  obtain ⟨actualSource, actualCandidate, hActualSourceRef, _, hActualQ, hSearch,
      hColumn, hCut, hFront⟩ :=
    copy.candidate_frontier hLast hValid hUnmarked hCandidate hCandidateRight.le
  obtain ⟨expected, hExpectedRef, hExpectedCell⟩ :=
    Canonical.frame_node_of_cellAt candidateCopy.output_read
  have hColumns : expected.1 = actualCandidate.1 := Fin.ext
    ((congrArg Ref.column hExpectedRef).trans candidateCopy.source_column |>.trans hColumn.symm)
  have hExpectedFront : Frame.frontierAt hValid.toOrdered copy.read.outputCell.row hCut expected.1 =
      expected := by
    apply Frame.frontierAt_eq_of_upper_barrier hValid.toOrdered hCut
    · change (G.cell expected).row ≤ _
      rw [hExpectedCell, hCandidateRow, hSourceRow]
      rcases eq_or_lt_of_le (Frame.Q_height_le hNormal.toOrdered hCandidate) with he | hl
      · exact le_of_eq (congrArg _ he)
      · exact (Row.lift_strictMono hRootCandidate hl).le
    · intro upper hUpper
      have hSpec := Frame.upper_spec hUpper
      have hColumnRef := congrArg Ref.column hExpectedRef
      have hIndexRef := congrArg Ref.index hExpectedRef
      have hUpperRef : Frame.ref upper =
          ⟨candidateCopy.outputRef.column, candidateCopy.outputRef.index + 1⟩ := by
        simp only [Frame.ref, Ref.mk.injEq]
        exact ⟨(congrArg Fin.val hSpec.1).trans hColumnRef, by
          change expected.2.val = candidateCopy.outputRef.index at hIndexRef
          omega⟩
      have hActualRead := Canonical.cellAt_of_frame_node result upper
      rw [hUpperRef] at hActualRead
      have hCellEq : G.cell upper = upperCell := Except.ok.inj (hActualRead.symm.trans hUpperRead)
      change copy.read.outputCell.row < (G.cell upper).row
      rw [hSourceRow, hCellEq, hUpperRow]
      exact Row.lift_strictMono hRootSource
        (Frame.Q_upper_gt hNormal.toOrdered hCandidate hCandidateUpper)
  rw [hColumns, hFront] at hExpectedFront
  have hActualRef : Frame.ref actualCandidate = candidateCopy.outputRef :=
    (congrArg Frame.ref hExpectedFront).trans hExpectedRef
  exact ⟨actualSource, actualCandidate, hActualSourceRef, hActualRef, hActualQ,
    by simpa only [hActualRef] using hSearch⟩

end EffectiveCopyOccurrence
end OmegaY.Expansion

#print axioms OmegaY.Expansion.EffectiveCopyOccurrence.candidate_eq_raised_top
