import WyPto.Tie.NonmarkerEq
import OmegaY.Expansion.RootBoundaryTailRecognition
import OmegaY.Expansion.ActualRootCrossingRecognition

/-!
# (TIE) when the source search crosses the root column

Phyrion's `recognize_of_root_boundary_path`, with the last record kept: the copy's search runs
from its first candidate to the boundary node of column `x₀` and on to a last record `z'` whose
father is the copy's father. The copy keeps the source value (fixed father), and
`v(blocker) ≤ v(z')`. At the highest root with `root = blocker`, `z'` is Phyrion's new last
record at the cut. In the other cases the last record keeps its original reference.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

namespace AnySourceBlockerPacket

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start result : Mountain} {references : List Ref}
  {source parent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references source parent result)

theorem root_boundary_eq
    (hLast : 1 < last) {copies startCopies : Nat} (hCopies : 0 < copies)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hStartRun : (forIn (List.range startCopies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    (preserved : PreservesColumns start result)
    (hStartValid : MountainValid start) (hWidth : 0 < start.size)
    {root : (Frame.ofMountain p.reduced).Node}
    (hRootReal : Real root) (hRootColumn : root.1.val = p.root.column)
    (tail : ParentPath (Frame.ofMountain p.reduced) root packet.blocker)
    (hRootLow : (Frame.ofMountain p.reduced).height root ≤ (Frame.ofMountain result).height packet.pair.u)
    (hRootHigh : ∀ upper, (Frame.ofMountain p.reduced).upper root = some upper →
      (Frame.ofMountain result).height packet.pair.u < (Frame.ofMountain p.reduced).height upper)
    (hLow : (Frame.ofMountain result).height packet.pair.u < p.lastTop.row)
    (hKnown : ∀ (node father : (Frame.ofMountain result).Node),
      node.1.val < start.size → Real node →
      (Frame.ofMountain result).rawParent node = some father →
        (Frame.ofMountain result).P node = some father)
    {q : (Frame.ofMountain result).Node}
    (hQ : (Frame.ofMountain result).Q packet.pair.u = some q)
    {boundary : (Frame.ofMountain start).Node}
    (hBoundaryColumn : boundary.1.val = start.size - 1)
    (hBoundaryFront : frontierAt hStartValid.toOrdered
      ((Frame.ofMountain result).height packet.pair.u)
      (Frame.one_le_height (expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun).toOrdered
        packet.pair.u_real) boundary.1 = boundary)
    (path : ParentPath (Frame.ofMountain result) q (preserved.mapNode boundary)) :
    ∃ z' : (Frame.ofMountain result).Node,
      (root = packet.blocker ∨ Frame.ref z' = Frame.ref packet.blocker) ∧
      ParentPath (Frame.ofMountain result) (preserved.mapNode boundary) z' ∧
      (Frame.ofMountain result).P z' = some packet.pair.parent ∧
      (Frame.ofMountain result).value packet.pair.u = (Frame.ofMountain p.reduced).value source ∧
      (Frame.ofMountain p.reduced).value packet.blocker ≤ (Frame.ofMountain result).value z' ∧
      ((Frame.ofMountain result).value packet.pair.u = (Frame.ofMountain result).value z' →
        findParentAux result ((Frame.ofMountain result).value packet.pair.u + 1)
          packet.pair.u.1.val (Frame.ref packet.pair.u) = .ok (Frame.ref z')) ∧
      ((Frame.ofMountain result).value packet.pair.u ≠ (Frame.ofMountain result).value z' →
        ∀ (r : Ref) (rc : Cell),
          findParentAux result ((Frame.ofMountain result).value packet.pair.u + 1)
            packet.pair.u.1.val (Frame.ref packet.pair.u) = .ok r →
          cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value packet.pair.u) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hLegal := build_success_legal p.initial_build
  have hNormal := build_normal_of_success p.reduced_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hSourcePreserved := p.expandDiagram_reduced_preserved hLast hCopies hRun
  have hStartNormal := p.blocks_normal_of_left_recognition hLast hStartRun preserved hValid.toOrdered hKnown
  have hCut := Frame.one_le_height hValid.toOrdered packet.pair.u_real
  have hZLe : packet.blocker.1.val ≤ p.root.column :=
    (tail.column_le hNormal.toOrdered).trans_eq hRootColumn
  have hParentFixed : parent.1.val < p.root.column :=
    (Frame.P_column_lt hNormal.toOrdered packet.source_last_parent).trans_le hZLe
  have hParentRef : Frame.ref packet.pair.parent = Frame.ref parent := by
    rcases packet.pair.parent_origin with ⟨_, hRef, _⟩ | ⟨hRoot, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (ne_of_lt hParentFixed hRoot)
    · exact False.elim (not_lt_of_ge hParentFixed.le hRight)
  have heParent : hSourcePreserved.mapNode parent = packet.pair.parent :=
    Executable.ref_injective G ((hSourcePreserved.mapNode_ref parent).trans hParentRef.symm)
  have hZRef : Frame.ref packet.pair.z = Frame.ref packet.blocker := by
    rcases packet.pair.z_origin with ⟨_, hRef, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (not_lt_of_ge hZLe hRight)
  have heZ : hSourcePreserved.mapNode packet.blocker = packet.pair.z :=
    Executable.ref_injective G ((hSourcePreserved.mapNode_ref packet.blocker).trans hZRef.symm)
  have hSmall := ((expandDiagram_equations hLegal hRun).1.rawParent_value_lt
    hValid packet.pair.u_real packet.pair.u_parent).2
  have hRaw : ∀ (current father : G.Node), Frame.Real current →
      G.rawParent current = some father → G.P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hPu := hRaw _ _ packet.pair.u_real packet.pair.u_parent
  have hValue : G.value packet.pair.u = F.value source :=
    (congrArg Cell.value packet.pair.u_cell).trans
      (packet.pair.uCopy.value_of_fixed_parent_expansion hLast hLegal hRun packet.source_parent
        hParentFixed)
  have finish : ∀ z' : G.Node, (root = packet.blocker ∨ Frame.ref z' = Frame.ref packet.blocker) →
      ParentPath G (preserved.mapNode boundary) z' →
      G.P z' = some packet.pair.parent → F.value packet.blocker ≤ G.value z' →
      ∃ z' : G.Node, (root = packet.blocker ∨ Frame.ref z' = Frame.ref packet.blocker) ∧
        ParentPath G (preserved.mapNode boundary) z' ∧
        G.P z' = some packet.pair.parent ∧ G.value packet.pair.u = F.value source ∧
        F.value packet.blocker ≤ G.value z' ∧
        (G.value packet.pair.u = G.value z' →
          findParentAux result (G.value packet.pair.u + 1) packet.pair.u.1.val
            (Frame.ref packet.pair.u) = .ok (Frame.ref z')) ∧
        (G.value packet.pair.u ≠ G.value z' →
          ∀ (r : Ref) (rc : Cell),
            findParentAux result (G.value packet.pair.u + 1) packet.pair.u.1.val
              (Frame.ref packet.pair.u) = .ok r →
            cellAt result r = .ok rc → rc.value ≠ G.value packet.pair.u) := by
    intro z' hSameRef hBz hPz hle
    have hle' : G.value packet.pair.u ≤ G.value z' := by
      rw [hValue]; exact packet.source_value.trans hle
    obtain ⟨hE, hN⟩ := WyPto.Tie.eqAt_of_pair hValid.toOrdered packet.pair.u_real hPu hPz hQ
      (path.trans hBz) hle'
    exact ⟨z', hSameRef, hBz, hPz, hValue, hle, hE, hN⟩
  have hBoundaryEq : frontierAt hStartValid.toOrdered (G.height packet.pair.u) hCut
      ⟨start.size - 1, by change start.size - 1 < start.size; omega⟩ = boundary := by
    have hc : (⟨start.size - 1, by change start.size - 1 < start.size; omega⟩ :
        Fin (Frame.ofMountain start).width) = boundary.1 := Fin.ext hBoundaryColumn.symm
    simpa only [hc] using hBoundaryFront
  by_cases hBefore : root.2.val < p.root.index
  · obtain ⟨upper, hUpper⟩ := p.root_upper_of_before_badRoot hRootColumn hBefore
    obtain ⟨original, hOriginalRef, _, hRootPath⟩ :=
      p.blocks_low_root_frontier_path_of_left_recognition hLast hStartRun preserved hValid.toOrdered
        hKnown hRootReal hRootColumn hBefore hUpper hStartValid hWidth hCut hRootLow (hRootHigh upper hUpper)
    rw [hBoundaryEq] at hRootPath
    have hMapped := preserved.mapNode_parentPath hStartNormal.toOrdered hValid.toOrdered hRootPath
    have heOriginal : preserved.mapNode original = hSourcePreserved.mapNode root :=
      Executable.ref_injective G ((preserved.mapNode_ref original).trans
        (hOriginalRef.trans (hSourcePreserved.mapNode_ref root).symm))
    rw [heOriginal] at hMapped
    have hTailMapped := hSourcePreserved.mapNode_parentPath hNormal.toOrdered hValid.toOrdered tail
    rw [heZ] at hTailMapped
    have hLastP := hSourcePreserved.mapNode_P hNormal.toOrdered hValid.toOrdered packet.source_last_parent
    rw [heZ, heParent] at hLastP
    refine finish _ (.inr hZRef) (hMapped.trans hTailMapped) hLastP ?_
    rw [← heZ, show G.value (hSourcePreserved.mapNode packet.blocker) = F.value packet.blocker from
      congrArg Cell.value (hSourcePreserved.mapNode_cell packet.blocker)]
  · have hAt : root.2.val = p.root.index := by
      by_contra hn
      have hHigh := p.root_node_after_badRoot_is_high hLast hRootColumn (by omega)
      exact not_lt_of_ge (hHigh.trans hRootLow) hLow
    have hRootRef : Frame.ref root = p.root := congrArg₂ Ref.mk hRootColumn hAt
    have hSourceLarge : 1 < F.value source := by
      have hp := P_value hNormal.toOrdered packet.source_parent
      dsimp [F]
      omega
    have hRootLarge : 1 < F.value root :=
      (hSourceLarge.trans_le packet.source_value).trans_le (tail.value_le hNormal.toOrdered)
    obtain ⟨rootParent, hRootParent⟩ := hNormal.parent_exists hRootLarge
    obtain ⟨original, z, hOriginalRef, _, hRootPath, hLastEdge, hBarrier⟩ :=
      p.blocks_highest_root_records_at_cut hLast hStartRun preserved hValid.toOrdered hKnown
        hRootRef hRootParent hStartValid hWidth hCut hRootLow hLow
    rw [hBoundaryEq] at hRootPath
    have hMapped := preserved.mapNode_parentPath hStartNormal.toOrdered hValid.toOrdered hRootPath
    have hLastMapped := preserved.mapNode_P hStartNormal.toOrdered hValid.toOrdered hLastEdge
    have heOriginal : preserved.mapNode original = hSourcePreserved.mapNode rootParent :=
      Executable.ref_injective G ((preserved.mapNode_ref original).trans
        (hOriginalRef.trans (hSourcePreserved.mapNode_ref rootParent).symm))
    rw [heOriginal] at hLastMapped
    by_cases hSame : root = packet.blocker
    · have hRootP : F.P root = some parent := hSame ▸ packet.source_last_parent
      have heRootParent : rootParent = parent := Option.some.inj (hRootParent.symm.trans hRootP)
      rw [heRootParent, heParent] at hLastMapped
      have hValue : G.value packet.pair.u = F.value source :=
        (congrArg Cell.value packet.pair.u_cell).trans
          (packet.pair.uCopy.value_of_fixed_parent_expansion hLast hLegal hRun packet.source_parent hParentFixed)
      have hUBarrier : G.value packet.pair.u ≤ G.value (preserved.mapNode z) := by
        rw [hValue, show G.value (preserved.mapNode z) = (Frame.ofMountain start).value z from
          congrArg Cell.value (preserved.mapNode_cell z)]
        exact packet.source_value.trans (hSame ▸ hBarrier)
      refine finish _ (.inl hSame) hMapped hLastMapped ?_
      rw [show G.value (preserved.mapNode z) = (Frame.ofMountain start).value z from
        congrArg Cell.value (preserved.mapNode_cell z)]
      exact hSame ▸ hBarrier
    · have hTail : ParentPath F rootParent packet.blocker := by
        cases tail with
        | refl _ => exact (hSame rfl).elim
        | cons hEdge rest =>
          have he := Option.some.inj (hEdge.symm.trans hRootParent)
          exact he ▸ rest
      have hTailMapped := hSourcePreserved.mapNode_parentPath hNormal.toOrdered hValid.toOrdered hTail
      rw [heZ] at hTailMapped
      have hLastP := hSourcePreserved.mapNode_P hNormal.toOrdered hValid.toOrdered packet.source_last_parent
      rw [heZ, heParent] at hLastP
      refine finish _ (.inr hZRef) (hMapped.trans (.cons hLastMapped hTailMapped)) hLastP ?_
      rw [← heZ, show G.value (hSourcePreserved.mapNode packet.blocker) = F.value packet.blocker from
        congrArg Cell.value (hSourcePreserved.mapNode_cell packet.blocker)]

end AnySourceBlockerPacket

namespace ExecutedNodeCopy

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}
  (execution : ExecutedNodeCopy origin)

/-- **(TIE) for a fixed father and a source search crossing the root column**, at a final low
copied node. -/
theorem fixed_root_crossing_eq (hLast : 1 < last) {copies : Nat}
    (hCopies : 0 < copies) (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent root : (Frame.ofMountain p.reduced).Node}
    (packet : AnySourceBlockerPacket p origin.block origin.start origin.references
      execution.source parent (origin.before.push origin.column))
    (hFixed : parent.1.val < p.root.column)
    (hCandidateRight : p.root.column < packet.candidate.1.val)
    (hRootReal : Real root) (hRootColumn : root.1.val = p.root.column)
    (rootPath : ParentPath (Frame.ofMountain p.reduced) packet.candidate root)
    (tail : ParentPath (Frame.ofMountain p.reduced) root packet.blocker)
    (hRootLow : (Frame.ofMountain p.reduced).height root ≤ execution.copy.read.outputCell.row)
    (hRootHigh : ∀ upper, (Frame.ofMountain p.reduced).upper root = some upper →
      execution.copy.read.outputCell.row < (Frame.ofMountain p.reduced).height upper)
    (hLow : (Frame.ofMountain result).height node < p.lastTop.row)
    (hRef : Frame.ref node = execution.copy.outputRef) :
    let preserved := origin.state.start_preserved.trans
      ((PreservesColumns.push origin.before origin.column).trans origin.preserved)
    ∃ (boundary : (Frame.ofMountain origin.start).Node) (z' : (Frame.ofMountain result).Node)
        (hCut : (1 : Row) ≤ (Frame.ofMountain result).height node),
      boundary.1.val = origin.start.size - 1 ∧
      frontierAt origin.state.start_valid.toOrdered
        ((Frame.ofMountain result).height node) hCut boundary.1 = boundary ∧
      (root = packet.blocker ∨ Frame.ref z' = Frame.ref packet.blocker) ∧
      ParentPath (Frame.ofMountain result) (preserved.mapNode boundary) z' ∧
      (Frame.ofMountain result).P z' = (Frame.ofMountain result).P node ∧
      (∃ par' : (Frame.ofMountain result).Node, (Frame.ofMountain result).P node = some par' ∧
        Frame.ref par' = Frame.ref parent) ∧
      (Frame.ofMountain result).value node = (Frame.ofMountain p.reduced).value execution.source ∧
      (Frame.ofMountain p.reduced).value packet.blocker ≤ (Frame.ofMountain result).value z' ∧
      ((Frame.ofMountain result).value node = (Frame.ofMountain result).value z' →
        findParentAux result ((Frame.ofMountain result).value node + 1)
          node.1.val (Frame.ref node) = .ok (Frame.ref z')) ∧
      ((Frame.ofMountain result).value node ≠ (Frame.ofMountain result).value z' →
        ∀ (r : Ref) (rc : Cell),
          findParentAux result ((Frame.ofMountain result).value node + 1)
            node.1.val (Frame.ref node) = .ok r →
          cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value node) := by
  intro preserved
  let comparison := packet.extend origin.preserved
  have hLegal := build_success_legal p.initial_build
  have hRawAll : ∀ (current father : (Frame.ofMountain result).Node), Real current →
      (Frame.ofMountain result).rawParent current = some father →
        (Frame.ofMountain result).P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hLeft : ∀ (current father : (Frame.ofMountain result).Node),
      current.1.val < node.1.val → Real current →
      (Frame.ofMountain result).rawParent current = some father →
        (Frame.ofMountain result).P current = some father :=
    fun current father _ hReal h => hRawAll current father hReal h
  have hCurrent : comparison.pair.u = node := Executable.ref_injective _
    (comparison.pair.u_ref.trans ((comparison.pair.uCopy.unique execution.copy).1.trans hRef.symm))
  obtain ⟨q, boundary, hCut, hQ, hBoundaryColumn, hBoundaryFront, path⟩ :=
    execution.candidate_root_boundary_path hLast hRun packet.source_parent hFixed
      packet.source_candidate hCandidateRight rootPath hRootColumn hRef hLeft
  have hRead := Canonical.cellAt_of_frame_node result node
  rw [hRef, execution.copy.output_read] at hRead
  have hRow : (Frame.ofMountain result).height node = execution.copy.read.outputCell.row :=
    congrArg Cell.row (Except.ok.inj hRead).symm
  have hStartBefore : origin.start.size ≤ node.1.val :=
    origin.state.start_preserved.size_le.trans_eq origin.target_column
  have hWidth : 0 < origin.start.size := by
    have hSize := origin.state.start_size
    omega
  obtain ⟨z', hSameRef, hBz, hPz, hValue, hle, hE, hN⟩ := comparison.root_boundary_eq hLast hCopies hRun
    origin.start_run preserved origin.state.start_valid hWidth hRootReal hRootColumn tail
    (by simpa only [hCurrent, hRow] using hRootLow)
    (by simpa only [hCurrent, hRow] using hRootHigh)
    (by simpa only [hCurrent] using hLow)
    (fun current father hBefore hReal hRaw =>
      hLeft current father (hBefore.trans_le hStartBefore) hReal hRaw)
    (by simpa only [hCurrent] using hQ) hBoundaryColumn
    (by simpa only [hCurrent] using hBoundaryFront) path
  have hPu := hRawAll _ _ comparison.pair.u_real comparison.pair.u_parent
  have hParentRef : Frame.ref comparison.pair.parent = Frame.ref parent := by
    rcases comparison.pair.parent_origin with ⟨_, hRef, _⟩ | ⟨hRoot, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (ne_of_lt hFixed hRoot)
    · exact False.elim (not_lt_of_ge hFixed.le hRight)
  rw [hCurrent] at hValue hE hN hPu
  refine ⟨boundary, z', hCut, hBoundaryColumn, hBoundaryFront, hSameRef, hBz, hPz.trans hPu.symm,
    ⟨_, hPu, hParentRef⟩, hValue, hle, hE, hN⟩

end ExecutedNodeCopy
end OmegaY.Expansion

#print axioms OmegaY.Expansion.AnySourceBlockerPacket.root_boundary_eq
#print axioms OmegaY.Expansion.ExecutedNodeCopy.fixed_root_crossing_eq
