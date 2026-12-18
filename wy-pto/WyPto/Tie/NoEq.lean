import WyPto.Tie.TopLand
import WyPto.Tie.RootParentEq
import OmegaY.Expansion.ActualNondirectBlocker

/-!
# No equality in the source ⇒ no equality in the copy (unmarked sources)

Step 3 of the assembly of `HypTieD1` (notes/42-tie-lean.md): for an unmarked source whose equality
search (threshold `v + 1`) meets no node of its own value, the copy's equality search meets none
either. The case split follows Phyrion's `low_copied_step_of_boundary_nonmarker`.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

/-- The equality search from `u` (threshold `v(u) + 1`) meets no node of value `v(u)`. -/
def NoEqAt (D : Mountain) (u : (Frame.ofMountain D).Node) : Prop :=
  ∀ (r : Ref) (rc : Cell),
    findParentAux D ((Frame.ofMountain D).value u + 1) u.1.val (Frame.ref u) = .ok r →
    cellAt D r = .ok rc → rc.value ≠ (Frame.ofMountain D).value u

/-- Without equality, no record on the chain from the first candidate has the source's value. -/
theorem ne_of_noEqAt {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    {u par q b : (Frame.ofMountain M).Node} (hNo : NoEqAt M u)
    (hP : (Frame.ofMountain M).P u = some par) (hQ : (Frame.ofMountain M).Q u = some q)
    (path : Frame.ParentPath (Frame.ofMountain M) q b) (hb : (Frame.ofMountain M).P b = some par) :
    (Frame.ofMountain M).value b ≠ (Frame.ofMountain M).value u := by
  intro hv
  exact hNo _ _ (WyPto.Chain.search_succ_of_record hF hP hQ path hb hv)
    (WyPto.Chain.cellAt_frame_node M b) hv

namespace ExecutedNodeCopy

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}

theorem nonmarker_noeq (execution : ExecutedNodeCopy origin) (hLast : 1 < last) {copies : Nat}
    (hCopies : 0 < copies) (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hUnmarked : ¬ BucketMem p.marked execution.source.1.val (Frame.ref execution.source))
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hLow : (Frame.ofMountain result).height node < p.lastTop.row)
    (hRef : Frame.ref node = execution.copy.outputRef)
    (hNo : NoEqAt p.reduced execution.source) :
    NoEqAt result node := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hNormal := build_normal_of_success p.reduced_build
  have hF := hNormal.toOrdered
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRaw : ∀ (current father : G.Node), Frame.Real current →
      G.rawParent current = some father → G.P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  by_cases hDirect : F.Q execution.source = some parent
  · exact WyPto.Tie.nonmarker_direct_noeq execution hLast hRun hUnmarked hParent hDirect hRef
  by_cases hRight : p.root.column < parent.1.val
  · obtain ⟨b, _, ⟨q, hQ, path⟩, hPb, _, _, hN⟩ :=
      WyPto.Tie.nonmarker_right_eq execution hLast hRun hParent hDirect hRight hUnmarked hRef
    exact hN (fun h => ne_of_noEqAt hF hNo hParent hQ path hPb h.symm)
  by_cases hAt : parent.1.val = p.root.column
  · obtain ⟨b, _, ⟨q, hQ, path⟩, hPb, _, _, hN⟩ :=
      execution.nonmarker_root_eq hLast hRun hParent hDirect hAt hUnmarked hRef
    exact hN (fun h => ne_of_noEqAt hF hNo hParent hQ path hPb h.symm)
  have hFixed : parent.1.val < p.root.column := by omega
  obtain ⟨candidate, hCandidate, _⟩ := (Frame.P_iff hF).mp hParent
  -- the common finish for a packet over the final mountain
  have finishTie : ∀ (packet : AnySourceBlockerPacket p origin.block origin.start
      origin.references execution.source parent result) (z' : G.Node),
      Frame.ref packet.pair.u = execution.copy.outputRef →
      AnySourceBlockerPacket.TieAt G packet.pair.u packet.pair.parent (F.value execution.source)
        (F.value packet.blocker) z' result → NoEqAt result node := by
    intro packet z' hu ⟨_, hValue, hle, _, hN⟩
    have hCur : packet.pair.u = node := Executable.ref_injective G (hu.trans hRef.symm)
    rw [hCur] at hN hValue
    apply hN
    intro h
    have hb : F.value packet.blocker = F.value execution.source := by
      have h2 : F.value packet.blocker ≤ F.value execution.source :=
        hle.trans (h.symm.trans hValue).le
      exact le_antisymm h2 packet.source_value
    exact ne_of_noEqAt hF hNo hParent packet.source_candidate packet.source_path
      packet.source_last_parent hb
  have hKnown : ∀ (current father : G.Node), current.1.val < origin.start.size → Real current →
      G.rawParent current = some father → G.P current = some father :=
    fun current father _ hReal h => hRaw current father hReal h
  have hRead := Canonical.cellAt_of_frame_node result node
  rw [hRef, execution.copy.output_read] at hRead
  have hRow : G.height node = execution.copy.read.outputCell.row :=
    congrArg Cell.row (Except.ok.inj hRead).symm
  have hSourceLow : F.height execution.source < p.lastTop.row :=
    execution.copy.read.source_row_le_output.trans_lt (hRow ▸ hLow)
  rcases lt_trichotomy candidate.1.val p.root.column with hCL | hCE | hCR
  · -- first candidate left of the root column
    obtain ⟨comparison, hCurrentRef⟩ := execution.any_last_blocker hLast hParent hDirect
    have hCandidateEq : comparison.candidate = candidate :=
      Option.some.inj (comparison.source_candidate.symm.trans hCandidate)
    obtain ⟨z', _, hTie⟩ := comparison.fixed_candidate_eq hLast hCopies hRun
      (by rw [hCandidateEq]; exact hCL)
    exact finishTie comparison z' hCurrentRef hTie
  · -- first candidate in the root column
    obtain ⟨comparison, hCurrentRef⟩ := execution.any_last_blocker hLast hParent hDirect
    have hCandidateEq : comparison.candidate = candidate :=
      Option.some.inj (comparison.source_candidate.symm.trans hCandidate)
    rcases lt_trichotomy candidate.2.val p.root.index with hIL | hIE | hIG
    · obtain ⟨z', _, hTie⟩ := comparison.low_root_candidate_eq hLast hCopies hRun origin.start_run
        (by rw [hCandidateEq]; exact hCE) (by rw [hCandidateEq]; exact hIL) hKnown
      exact finishTie comparison z' hCurrentRef hTie
    · obtain ⟨z', _, hTie⟩ := comparison.highest_root_candidate_eq hLast hCopies hRun
        origin.start_run (by rw [hCandidateEq]; exact congrArg₂ Ref.mk hCE hIE) hSourceLow hKnown
      exact finishTie comparison z' hCurrentRef hTie
    · have hHigh := p.root_node_after_badRoot_is_high hLast hCE hIG
      have hRange := (Frame.Q_height_le hF hCandidate).trans execution.copy.read.source_row_le_output
      exact False.elim (not_lt_of_ge ((hHigh.trans hRange).trans_eq hRow.symm) hLow)
  · -- first candidate right of the root column
    rcases WyPto.Tie.fixed_nondirect_eq_cases execution hLast hRun hParent hDirect hFixed hRef with
      ⟨b, _, ⟨q, hQ, path⟩, hPb, _, _, hN⟩ | ⟨packet, hBlockerLeft⟩
    · exact hN (fun h => ne_of_noEqAt hF hNo hParent hQ path hPb h.symm)
    have hCandidateEq : packet.candidate = candidate :=
      Option.some.inj (packet.source_candidate.symm.trans hCandidate)
    have hPacketRight : p.root.column < packet.candidate.1.val := hCandidateEq ▸ hCR
    obtain ⟨lastBad, exited, prePath, hExit, tail, hRight', _⟩ :=
      packet.source_path.first_exit (inside := fun source => p.root.column < source.1.val)
        hPacketRight (not_lt_of_ge hBlockerLeft)
    have hNoBlocker : F.value packet.blocker ≠ F.value execution.source :=
      ne_of_noEqAt hF hNo hParent packet.source_candidate packet.source_path packet.source_last_parent
    by_cases hGood : exited.1.val < p.root.column
    · have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
        rw [execution.source_column]
        omega
      have hCur : (packet.extend origin.preserved).pair.u = node := Executable.ref_injective _
        ((packet.extend origin.preserved).pair.u_ref.trans
          (((packet.extend origin.preserved).pair.uCopy.unique execution.copy).1.trans hRef.symm))
      obtain ⟨_, hN⟩ := WyPto.Tie.fixed_exit_eq_state origin.after_state origin.after_history hLast
        origin.start_run packet hBefore origin.preserved hRun hFixed prePath hExit hRight' hGood tail
      rw [hCur] at hN
      exact hN (fun h => hNoBlocker h.symm)
    · have hRootColumn : exited.1.val = p.root.column := by omega
      have rootPath : ParentPath F packet.candidate exited := prePath.trans (.cons hExit (.refl _))
      have hRealSource := Frame.real_of_value_pos hF
        ((Frame.P_value hF hParent).1.trans (Frame.P_value hF hParent).2)
      have hCut := Frame.one_le_height hF hRealSource
      have hCandidateFront : frontierAt hF (F.height execution.source) hCut packet.candidate.1 =
          packet.candidate := by
        apply frontierAt_eq_of_upper_barrier hF hCut
          (Frame.Q_height_le hF packet.source_candidate)
        intro upper hUpper
        exact Frame.Q_upper_gt hF packet.source_candidate hUpper
      have hRootFront := rootPath.frontierAt_of_source_frontier hNormal hCut hCandidateFront
      have hRootSpec := frontierAt_spec hF hCut exited.1
      have hRootReal : Real exited := hRootFront ▸ hRootSpec.2.1
      have hRootLow : F.height exited ≤ F.height execution.source := by
        simpa only [hRootFront] using hRootSpec.2.2.1
      have hRootHigh : ∀ upper, F.upper exited = some upper →
          F.height execution.source < F.height upper := by
        simpa only [hRootFront] using hRootSpec.2.2.2.2
      obtain ⟨_, z', _, _, _, _, _, _, _, hValue, hle, _, hN⟩ :=
        execution.fixed_root_crossing_eq hLast hCopies hRun packet hFixed hPacketRight hRootReal
          hRootColumn rootPath tail (hRootLow.trans execution.copy.read.source_row_le_output)
          (fun upper hUpper => execution.copy.row_lt_root_height hLast
            ((congrArg Fin.val (Frame.upper_spec hUpper).1).trans hRootColumn)
            (hRootHigh upper hUpper))
          hLow hRef
      apply hN
      intro h
      apply hNoBlocker
      have h2 : F.value packet.blocker ≤ F.value execution.source :=
        hle.trans (h.symm.trans hValue).le
      exact le_antisymm h2 packet.source_value

end ExecutedNodeCopy
end OmegaY.Expansion

#print axioms OmegaY.Expansion.ne_of_noEqAt
#print axioms OmegaY.Expansion.ExecutedNodeCopy.nonmarker_noeq
