import WyPto.Tie.RootCandidateEq
import OmegaY.Expansion.ActualNonmarkerRootRecognition
import OmegaY.Expansion.ActualFixedCandidateRecognition

/-!
# (TIE) for a first candidate left of the root, and for a father in the root column

Phyrion's `recognize_fixed_candidate` and `nonmarker_root_recognition`, with the last record kept.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

namespace AnySourceBlockerPacket

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start result : Mountain} {references : List Ref}
  {sourceU sourceParent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references sourceU sourceParent result)

/-- **(TIE) when the source's first candidate lies left of the root column.** The last record of
the copy is the image of the source's. -/
theorem fixed_candidate_eq
    (hLast : 1 < last) {copies : Nat} (hCopies : 0 < copies)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hFixed : packet.candidate.1.val < p.root.column) :
    ∃ z' : (Frame.ofMountain result).Node,
      Frame.ref z' = Frame.ref packet.blocker ∧
      TieAt (Frame.ofMountain result) packet.pair.u packet.pair.parent
        ((Frame.ofMountain p.reduced).value sourceU)
        ((Frame.ofMountain p.reduced).value packet.blocker) z' result := by
  let G := Frame.ofMountain result
  have hLegal := build_success_legal p.initial_build
  have hNormal := build_normal_of_success p.reduced_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hPreserved := p.expandDiagram_reduced_preserved hLast hCopies hRun
  have hSourceReal := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered packet.source_parent).1.trans
      (Frame.P_value hNormal.toOrdered packet.source_parent).2)
  obtain ⟨u, hURef, _, hQ, _⟩ := packet.pair.uCopy.candidate_eq_fixed
    hLast hValid hPreserved hSourceReal packet.source_candidate hFixed
  have heU : u = packet.pair.u := Executable.ref_injective G (hURef.trans packet.pair.u_ref.symm)
  subst u
  have hZFixed : packet.blocker.1.val < p.root.column :=
    (packet.source_path.column_le hNormal.toOrdered).trans_lt hFixed
  have hParentFixed : sourceParent.1.val < p.root.column :=
    (Frame.P_column_lt hNormal.toOrdered packet.source_last_parent).trans hZFixed
  have hZRef : Frame.ref packet.pair.z = Frame.ref packet.blocker := by
    rcases packet.pair.z_origin with ⟨_, hRef, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (not_lt_of_ge hZFixed.le hRight)
  have hParentRef : Frame.ref packet.pair.parent = Frame.ref sourceParent := by
    rcases packet.pair.parent_origin with ⟨_, hRef, _⟩ | ⟨hRoot, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (ne_of_lt hParentFixed hRoot)
    · exact False.elim (not_lt_of_ge hParentFixed.le hRight)
  have heZ : hPreserved.mapNode packet.blocker = packet.pair.z :=
    Executable.ref_injective G ((hPreserved.mapNode_ref packet.blocker).trans hZRef.symm)
  have heParent : hPreserved.mapNode sourceParent = packet.pair.parent :=
    Executable.ref_injective G ((hPreserved.mapNode_ref sourceParent).trans hParentRef.symm)
  have hPath := hPreserved.mapNode_parentPath hNormal.toOrdered hValid.toOrdered packet.source_path
  rw [heZ] at hPath
  have hLastParent := hPreserved.mapNode_P hNormal.toOrdered hValid.toOrdered packet.source_last_parent
  rw [heZ, heParent] at hLastParent
  refine ⟨packet.pair.z, hZRef, packet.tieAt_of_record hLast hRun hParentFixed hQ hPath
    hLastParent ?_⟩
  rw [← heZ, show G.value (hPreserved.mapNode packet.blocker) =
    (Frame.ofMountain p.reduced).value packet.blocker from
      congrArg Cell.value (hPreserved.mapNode_cell packet.blocker)]

end AnySourceBlockerPacket

namespace ExecutedNodeCopy

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}

/-- **(TIE) for an unmarked nondirect source whose father lies at or right of the root column.** -/
theorem nonmarker_parent_ge (execution : ExecutedNodeCopy origin) (hLast : 1 < last)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hNondirect : (Frame.ofMountain p.reduced).Q execution.source ≠ some parent)
    (hParentRoot : p.root.column ≤ parent.1.val)
    (hUnmarked : ¬ BucketMem p.marked execution.source.1.val (Frame.ref execution.source))
    (hRef : Frame.ref node = execution.copy.outputRef) :
    ∃ (blocker : (Frame.ofMountain p.reduced).Node) (z : (Frame.ofMountain result).Node),
      z.1.val = blocker.1.val + origin.block * (p.reduced.size - 1 - p.root.column) ∧
      ((Frame.ofMountain result).value node = (Frame.ofMountain result).value z ↔
        (Frame.ofMountain p.reduced).value execution.source = (Frame.ofMountain p.reduced).value blocker) ∧
      (∃ q, (Frame.ofMountain p.reduced).Q execution.source = some q ∧
        Frame.ParentPath (Frame.ofMountain p.reduced) q blocker) ∧
      (Frame.ofMountain p.reduced).P blocker = some parent ∧
      (Frame.ofMountain p.reduced).value execution.source ≤
        (Frame.ofMountain p.reduced).value blocker ∧
      ((Frame.ofMountain p.reduced).value execution.source =
          (Frame.ofMountain p.reduced).value blocker →
        findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val
          (Frame.ref node) = .ok (Frame.ref z)) ∧
      ((Frame.ofMountain p.reduced).value execution.source ≠
          (Frame.ofMountain p.reduced).value blocker →
        ∀ (r : Ref) (rc : Cell),
          findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val
            (Frame.ref node) = .ok r →
          cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value node) := by
  let G := Frame.ofMountain result
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRaw : ∀ (current father : G.Node), Frame.Real current →
      G.rawParent current = some father → G.P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  rcases origin.after_state.recorded_any_last_blocker origin.after_history hLast origin.start_run
      hParent execution.copy.state.next_lower hBefore with hDirect | hPacket
  · exact (hNondirect hDirect).elim
  obtain ⟨packet⟩ := hPacket
  let comparison := packet.extend origin.preserved
  have hCurrent : comparison.pair.u = node := Executable.ref_injective _
    (comparison.pair.u_ref.trans ((comparison.pair.uCopy.unique execution.copy).1.trans hRef.symm))
  have hZRight : p.root.column < packet.blocker.1.val :=
    hParentRoot.trans_lt (Frame.P_column_lt hNormal.toOrdered packet.source_last_parent)
  have hQRight : p.root.column < packet.candidate.1.val :=
    hZRight.trans_le (packet.source_path.column_le hNormal.toOrdered)
  have hQBefore := (Frame.Q_column_lt hNormal.toOrdered packet.source_candidate).trans hBefore
  obtain ⟨candidateCopy⟩ := origin.after_state.prior_effective_occurrence origin.after_history
    hLast hQRight hQBefore
  obtain ⟨zCopy, hZRefLocal, _⟩ :
      ∃ zCopy : EffectiveCopyOccurrence p origin.block origin.start origin.references
          packet.blocker (origin.before.push origin.column),
        Frame.ref packet.pair.z = zCopy.outputRef ∧
        (Frame.ofMountain (origin.before.push origin.column)).cell packet.pair.z =
          zCopy.read.outputCell := by
    rcases packet.pair.z_origin with ⟨hFixed, _⟩ | ⟨_, zCopy, hRef, hCell⟩
    · exact (not_lt_of_ge hFixed hZRight).elim
    · exact ⟨zCopy, hRef, hCell⟩
  have hZRef : Frame.ref comparison.pair.z = (zCopy.extend origin.preserved).outputRef := by
    change Frame.ref (origin.preserved.mapNode packet.pair.z) = zCopy.outputRef
    rw [origin.preserved.mapNode_ref]
    exact hZRefLocal
  have copiedPath := (origin.after_state.recorded_effective_path origin.after_history hLast
    packet.source_path hZRight hQBefore candidateCopy zCopy).preserve origin.preserved
  have hDistinct : packet.candidate ≠ parent := by
    intro he
    exact hNondirect (he ▸ packet.source_candidate)
  obtain ⟨actual, candidate, hActualRef, hCandidateRef, hQ, _⟩ :=
    comparison.pair.uCopy.candidate_eq_nondirect_nonmarker_of_parent_ge hLast hValid
      (execution.unmarked_indices hUnmarked) (candidateCopy.extend origin.preserved)
      packet.source_parent packet.source_candidate hParentRoot hDistinct
  have hActual : actual = comparison.pair.u := Executable.ref_injective _
    (hActualRef.trans comparison.pair.u_ref.symm)
  subst actual
  have path := copiedPath.toParentPath_of_recognition hValid.toOrdered
    (fun current father _ hReal h => hRaw current father hReal h)
    hCandidateRef hZRef (Frame.Q_real hValid.toOrdered comparison.pair.u_real hQ)
    (Frame.Q_column_lt hValid.toOrdered hQ)
  have hPu := hRaw _ _ comparison.pair.u_real comparison.pair.u_parent
  have hPz := hRaw _ _ comparison.pair.z_real comparison.pair.z_parent
  obtain ⟨hCmpEq, hCmpLt⟩ := origin.after_state.preserved_blocker_comparison origin.after_history
    hLast origin.start_run packet hBefore origin.preserved hLegal hRun
    (fun current father _ hReal h => hRaw current father hReal h)
    (fun current father _ _ hReal h => hRaw current father hReal h)
  have hle : G.value comparison.pair.u ≤ G.value comparison.pair.z := by
    rcases eq_or_lt_of_le packet.source_value with h | h
    · exact le_of_eq (hCmpEq.mpr h)
    · exact le_of_lt (hCmpLt.mpr h)
  obtain ⟨hE, hN⟩ := WyPto.Tie.eqAt_of_pair hValid.toOrdered comparison.pair.u_real hPu hPz hQ
    path hle
  rw [hCurrent] at hE hN hCmpEq
  have hColumn : comparison.pair.z.1.val =
      packet.blocker.1.val + origin.block * (p.reduced.size - 1 - p.root.column) :=
    (congrArg Ref.column hZRef).trans zCopy.data.destination.symm
  exact ⟨packet.blocker, comparison.pair.z, hColumn, hCmpEq,
    ⟨_, packet.source_candidate, packet.source_path⟩,
    packet.source_last_parent, packet.source_value,
    fun h => hE (hCmpEq.mpr h), fun h => hN (fun h' => h (hCmpEq.mp h'))⟩

/-- **(TIE) for an unmarked nondirect source whose father lies in the root column.** -/
theorem nonmarker_root_eq (execution : ExecutedNodeCopy origin) (hLast : 1 < last)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hNondirect : (Frame.ofMountain p.reduced).Q execution.source ≠ some parent)
    (hParentRoot : parent.1.val = p.root.column)
    (hUnmarked : ¬ BucketMem p.marked execution.source.1.val (Frame.ref execution.source))
    (hRef : Frame.ref node = execution.copy.outputRef) :
    ∃ (blocker : (Frame.ofMountain p.reduced).Node) (z : (Frame.ofMountain result).Node),
      (∃ q, (Frame.ofMountain p.reduced).Q execution.source = some q ∧
        Frame.ParentPath (Frame.ofMountain p.reduced) q blocker) ∧
      (Frame.ofMountain p.reduced).P blocker = some parent ∧
      (Frame.ofMountain p.reduced).value execution.source ≤
        (Frame.ofMountain p.reduced).value blocker ∧
      ((Frame.ofMountain p.reduced).value execution.source =
          (Frame.ofMountain p.reduced).value blocker →
        findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val
          (Frame.ref node) = .ok (Frame.ref z)) ∧
      ((Frame.ofMountain p.reduced).value execution.source ≠
          (Frame.ofMountain p.reduced).value blocker →
        ∀ (r : Ref) (rc : Cell),
          findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val
            (Frame.ref node) = .ok r →
          cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value node) := by
  obtain ⟨u, z, _, _, h⟩ :=
    execution.nonmarker_parent_ge hLast hRun hParent hNondirect hParentRoot.ge hUnmarked hRef
  exact ⟨u, z, h⟩

end ExecutedNodeCopy
end OmegaY.Expansion

#print axioms OmegaY.Expansion.AnySourceBlockerPacket.fixed_candidate_eq
#print axioms OmegaY.Expansion.ExecutedNodeCopy.nonmarker_root_eq
