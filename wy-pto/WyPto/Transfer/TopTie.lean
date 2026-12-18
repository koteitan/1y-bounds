import WyPto.Transfer.TieBound
import WyPto.Tie.TieOne
import OmegaY.Expansion.ActualCopiedBlockerCandidate

/-!
# Transport of a tie with value one

For a search at threshold two the path ends at a column top. If the
endpoint moves, the entire path moves. Its initial candidate cannot be
marked, since marking would propagate to the top.

The frontier argument is adapted from Phyrion, WO-PTO-Lean,
OmegaY/Expansion/ActualUnmarkedCandidate.lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b (Apache-2.0).
Changes: remove the father hypothesis and include raised sources.
-/

namespace OmegaY.Expansion
open Canonical Geometry

namespace EffectiveCopyOccurrence

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start : Mountain} {references : List Ref}
  {source : (Frame.ofMountain p.reduced).Node} {result : Mountain}
  (copy : EffectiveCopyOccurrence p block start references source result)

theorem candidate_eq_unmarked_top (hLast : 1 < last) (hValid : MountainValid result)
    (hUnmarked : source.2.val ∉ (p.marked[source.1.val]?.getD []).map Ref.index)
    {candidate : (Frame.ofMountain p.reduced).Node}
    (candidateCopy : EffectiveCopyOccurrence p block start references candidate result)
    (hSourceReal : Frame.Real source)
    (hCandidate : (Frame.ofMountain p.reduced).Q source = some candidate)
    (hCandidateUnmarked : candidate.2.val ∉ (p.marked[candidate.1.val]?.getD []).map Ref.index) :
    ∃ actualSource actualCandidate : (Frame.ofMountain result).Node,
      Frame.ref actualSource = copy.outputRef ∧
      Frame.ref actualCandidate = candidateCopy.outputRef ∧
      (Frame.ofMountain result).Q actualSource = some actualCandidate ∧
      nextCandidate result copy.outputRef = .ok candidateCopy.outputRef := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hNormal := build_normal_of_success p.reduced_build
  have hCandidateRight := candidateCopy.state.next_lower
  by_cases hSpecial : F.height source < copy.read.outputCell.row ∧
      ∃ up, F.upper candidate = some up
  · obtain ⟨hRaised, up, hu⟩ := hSpecial
    exact copy.candidate_eq_raised_top hLast hValid hUnmarked candidateCopy hSourceReal
      hCandidate hCandidateRight copy.state.next_lower hCandidateUnmarked hu hRaised
  obtain ⟨actualSource, actualCandidate, hSourceRef, _, hActualQ, hSearch,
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
      rw [hExpectedCell]
      rcases eq_or_lt_of_le (show F.height source ≤ copy.read.outputCell.row from
          copy.read.source_row_le_output) with he | hRaised
      · exact copy.stationary_unmarked_candidate_row_le hLast candidateCopy hCandidate
          hCandidateUnmarked he.symm
      obtain ⟨_, a, hs, hc⟩ := copy.raised_candidate_interval hLast hUnmarked hCandidate hRaised
      rw [candidateCopy.interval_row a hc hCandidateRight, copy.interval_row a hs copy.state.next_lower]
      rcases eq_or_lt_of_le (Frame.Q_height_le hNormal.toOrdered hCandidate) with he | hl
      · exact le_of_eq (congrArg _ he)
      · exact (Row.lift_strictMono (by simpa only [a.root_row] using hc.2.1) hl).le
    · intro upper hUpper
      cases hSourceUpper : F.upper candidate with
      | none =>
        rw [candidateCopy.top_upper_none hLast hSourceUpper hExpectedRef] at hUpper
        cases hUpper
      | some sourceUpper =>
        have hStationary : copy.read.outputCell.row = F.height source :=
          le_antisymm (le_of_not_gt fun h => hSpecial ⟨h, sourceUpper, hSourceUpper⟩)
            copy.read.source_row_le_output
        obtain ⟨upperCell, hUpperRead, hUpperRow⟩ :=
          candidateCopy.upper_lift_read hLast hCandidateUnmarked hSourceUpper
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
        have hBefore := Frame.Q_upper_gt hNormal.toOrdered hCandidate hSourceUpper
        have hRootUpper := candidateCopy.read.source_lower.trans
          ((Frame.Q_height_le hNormal.toOrdered hCandidate).trans hBefore.le)
        have hUpperLift := Row.lift_ge_source
          (candidateCopy.data.marker_data candidateCopy.read.marker candidateCopy.read.marker_mem).target_lower
          hRootUpper
        change copy.read.outputCell.row < (G.cell upper).row
        rw [hStationary, hCellEq, hUpperRow]
        exact hBefore.trans_le hUpperLift
  rw [hColumns, hFront] at hExpectedFront
  have hActualRef : Frame.ref actualCandidate = candidateCopy.outputRef :=
    (congrArg Frame.ref hExpectedFront).trans hExpectedRef
  exact ⟨actualSource, actualCandidate, hSourceRef, hActualRef, hActualQ,
    by simpa only [hActualRef] using hSearch⟩

end EffectiveCopyOccurrence
end OmegaY.Expansion

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

variable {f : List Nat} {l n k : Nat} {p : Preparation f l} {R : Mountain}
    {s : (Frame.ofMountain p.reduced).Node}
    {v : (Frame.ofMountain R).Node} {o : CopiedNodeOrigin p R v}

theorem one_unmarked (hr : Frame.Real s) (hv : (Frame.ofMountain p.reduced).value s = 1) :
    ¬ BucketMem p.marked s.1.val (Frame.ref s) := by
  intro hm
  obtain ⟨par, hp, _, _⟩ := p.real_marker_parent hr hm
  have hh := Frame.P_value p.reduced_valid.toOrdered hp
  rw [hv] at hh
  omega

theorem copy_one {block : Nat} {start : Mountain} {refs : List Ref}
    (copy : EffectiveCopyOccurrence p block start refs s R)
    (hl : 1 < l) (hr : Frame.Real s) (hv : (Frame.ofMountain p.reduced).value s = 1)
    (href : Frame.ref v = copy.outputRef) : (Frame.ofMountain R).value v = 1 := by
  have htop : (Frame.ofMountain p.reduced).upper s = none := by
    cases hu : (Frame.ofMountain p.reduced).upper s with
    | none => rfl
    | some up =>
      have := (build_normal_of_success p.reduced_build).upper_nontrivial s up hr hu
      omega
  have hc := cellAt_frame_node R v
  rw [href, copy.output_read] at hc
  rw [Frame.value, ← Except.ok.inj hc]
  exact (copy.top_of_source_top hl htop).2

theorem lands_one_right (ex : ExecutedNodeCopy o) (hl : 1 < l)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Frame.Real ex.source) (hv : (Frame.ofMountain p.reduced).value ex.source = 1)
    (href : Frame.ref v = ex.copy.outputRef)
    (h : Lands p.reduced ex.source k) (hk : p.root.column < k) :
    Lands R v (k + o.block * (p.reduced.size - 1 - p.root.column)) := by
  have hF := p.reduced_valid.toOrdered
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  obtain ⟨r, _, hf, _, _, rfl⟩ := h
  rw [hv] at hf
  obtain ⟨q, z, hQ, path, hz, hz1⟩ := source_two_path hF ex.source hr hf
  have hzc : z.1.val = r.column := congrArg Ref.column hz
  have hzr := hk.trans_eq hzc.symm
  have hzReal : Frame.Real z := Frame.real_of_value_pos hF (by rw [hz1]; decide)
  have hqr := hzr.trans_le (path.column_le hF)
  have hbefore : q.1.val < o.sourceColumn + 1 := by
    rw [← ex.source_column]
    exact (Frame.Q_column_lt hF hQ).trans (Nat.lt_succ_self _)
  have hqm : q.2.val ∉ (p.marked[q.1.val]?.getD []).map Ref.index := by
    intro hmk
    obtain ⟨m, hm, hi⟩ := List.mem_map.mp hmk
    have he : m = Frame.ref q := congrArg₂ Ref.mk (p.marker_iff.mp hm).1 hi
    exact one_unmarked hzReal hz1 (p.marked_at_parent_path_right path (he ▸ hm) hzr)
  obtain ⟨qc⟩ := o.after_state.prior_effective_occurrence o.after_history hl hqr hbefore
  obtain ⟨zc⟩ := o.after_state.prior_effective_occurrence o.after_history hl hzr
    ((path.column_le hF).trans_lt hbefore)
  have raw := (o.after_state.recorded_effective_path o.after_history hl path hzr hbefore
    qc zc).preserve o.preserved
  obtain ⟨u, a, hu, ha, hQ', _⟩ := ex.copy.candidate_eq_unmarked_top hl hValid
    (ex.unmarked_indices (one_unmarked hr hv)) (qc.extend o.preserved) hr hQ hqm
  have he : u = v := Executable.ref_injective _ (hu.trans href.symm)
  subst u
  let z' := zc.extend o.preserved
  obtain ⟨w, hw, _⟩ := Canonical.frame_node_of_cellAt z'.output_read
  have hv1 := copy_one ex.copy hl hr hv href
  have hw1 := copy_one z' hl hzReal hz1 hw
  have hvr : Frame.Real v := Frame.real_of_value_pos hValid.toOrdered (by rw [hv1]; decide)
  have path' := raw.toParentPath_of_recognition hValid.toOrdered
    (fun current father _ hReal h => by
      rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
      exact h)
    ha hw (Frame.Q_real hValid.toOrdered hvr hQ') (Frame.Q_column_lt hValid.toOrdered hQ')
  refine ⟨_, _, ?_, cellAt_frame_node R w, hw1.trans hv1.symm, ?_⟩
  · rw [hv1]
    exact search_two_of_path hValid.toOrdered hQ' path' hw1
  · rw [hw, ← hzc]
    exact z'.source_column

end WyPto.Chain

#print axioms WyPto.Chain.lands_one_right
