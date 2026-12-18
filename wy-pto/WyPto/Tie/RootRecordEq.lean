import WyPto.Tie.RootBoundaryEq

/-!
# (TIE) when the source's last record is a node of the root column

The case of `t⁻`: the source's father lies left of the root column and its last record is the
root-column node `root` (for `t⁻`, the root `ρ*`). Then the copy's equality search runs through the
boundary node of column `x₀` at the copy's height.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

namespace ExecutedNodeCopy

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}
  (execution : ExecutedNodeCopy origin)

theorem root_record_eq (hLast : 1 < last) {copies : Nat}
    (hCopies : 0 < copies) (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent candidate root : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hFixed : parent.1.val < p.root.column)
    (hCandidate : (Frame.ofMountain p.reduced).Q execution.source = some candidate)
    (hCandidateRight : p.root.column < candidate.1.val)
    (hRootColumn : root.1.val = p.root.column)
    (hPath : ParentPath (Frame.ofMountain p.reduced) candidate root)
    (hRootP : (Frame.ofMountain p.reduced).P root = some parent)
    (hLow : (Frame.ofMountain result).height node < p.lastTop.row)
    (hRef : Frame.ref node = execution.copy.outputRef) :
    let preserved := origin.state.start_preserved.trans
      ((PreservesColumns.push origin.before origin.column).trans origin.preserved)
    ∃ (boundary : (Frame.ofMountain origin.start).Node) (z' : (Frame.ofMountain result).Node)
        (hCut : (1 : Row) ≤ (Frame.ofMountain result).height node),
      boundary.1.val = origin.start.size - 1 ∧
      frontierAt origin.state.start_valid.toOrdered
        ((Frame.ofMountain result).height node) hCut boundary.1 = boundary ∧
      ParentPath (Frame.ofMountain result) (preserved.mapNode boundary) z' ∧
      (Frame.ofMountain result).P z' = (Frame.ofMountain result).P node ∧
      (∃ par' : (Frame.ofMountain result).Node, (Frame.ofMountain result).P node = some par' ∧
        Frame.ref par' = Frame.ref parent) ∧
      (Frame.ofMountain result).value node = (Frame.ofMountain p.reduced).value execution.source ∧
      (Frame.ofMountain p.reduced).value root ≤ (Frame.ofMountain result).value z' ∧
      ((Frame.ofMountain result).value node = (Frame.ofMountain result).value z' →
        findParentAux result ((Frame.ofMountain result).value node + 1)
          node.1.val (Frame.ref node) = .ok (Frame.ref z')) ∧
      ((Frame.ofMountain result).value node ≠ (Frame.ofMountain result).value z' →
        ∀ (r : Ref) (rc : Cell),
          findParentAux result ((Frame.ofMountain result).value node + 1)
            node.1.val (Frame.ref node) = .ok r →
          cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value node) := by
  intro preserved
  let F := Frame.ofMountain p.reduced
  have hNormal := build_normal_of_success p.reduced_build
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  rcases origin.after_state.recorded_any_last_blocker origin.after_history hLast origin.start_run
      hParent execution.copy.state.next_lower hBefore with hDirect | hPacket
  · have he := Option.some.inj (hCandidate.symm.trans hDirect)
    have hc : candidate.1.val = parent.1.val := congrArg (fun v => v.1.val) he
    omega
  obtain ⟨packet⟩ := hPacket
  have hCandidateEq : packet.candidate = candidate :=
    Option.some.inj (packet.source_candidate.symm.trans hCandidate)
  have hPath' : ParentPath F packet.candidate root := hCandidateEq ▸ hPath
  have hBlocker : packet.blocker = root := WyPto.Chain.chain_same_parent hNormal.toOrdered
    packet.source_path hPath' packet.source_last_parent hRootP
  have hPacketRight : p.root.column < packet.candidate.1.val := hCandidateEq ▸ hCandidateRight
  -- the root node is the frontier of its column at the source's height
  have hRealSource := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered hParent).1.trans (Frame.P_value hNormal.toOrdered hParent).2)
  have hCut := Frame.one_le_height hNormal.toOrdered hRealSource
  have hCandidateFront : frontierAt hNormal.toOrdered (F.height execution.source) hCut
      packet.candidate.1 = packet.candidate := by
    apply frontierAt_eq_of_upper_barrier hNormal.toOrdered hCut
      (Frame.Q_height_le hNormal.toOrdered packet.source_candidate)
    intro upper hUpper
    exact Frame.Q_upper_gt hNormal.toOrdered packet.source_candidate hUpper
  have hRootFront := hPath'.frontierAt_of_source_frontier hNormal hCut hCandidateFront
  have hRootSpec := frontierAt_spec hNormal.toOrdered hCut root.1
  have hRootReal : Real root := hRootFront ▸ hRootSpec.2.1
  have hRootLow : F.height root ≤ F.height execution.source := by
    simpa only [hRootFront] using hRootSpec.2.2.1
  have hRootHigh : ∀ upper, F.upper root = some upper →
      F.height execution.source < F.height upper := by
    simpa only [hRootFront] using hRootSpec.2.2.2.2
  have tail : ParentPath F root packet.blocker := hBlocker ▸ ParentPath.refl _
  obtain ⟨boundary, z', hCut', hBC, hBF, _, hBz, hPz, hPar, hValue, hle, hE, hN⟩ :=
    execution.fixed_root_crossing_eq hLast hCopies hRun packet hFixed hPacketRight hRootReal
      hRootColumn hPath' tail (hRootLow.trans execution.copy.read.source_row_le_output)
      (fun upper hUpper => execution.copy.row_lt_root_height hLast
        ((congrArg Fin.val (Frame.upper_spec hUpper).1).trans hRootColumn)
        (hRootHigh upper hUpper))
      hLow hRef
  refine ⟨boundary, z', hCut', hBC, hBF, hBz, hPz, hPar, hValue, ?_, hE, hN⟩
  rw [← hBlocker]
  exact hle

end ExecutedNodeCopy
end OmegaY.Expansion

#print axioms OmegaY.Expansion.ExecutedNodeCopy.root_record_eq
