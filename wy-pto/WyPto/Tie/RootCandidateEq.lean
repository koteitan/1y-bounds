import WyPto.Tie.NonmarkerEq
import OmegaY.Expansion.ActualHighestRootCandidateRecognition

/-!
# (TIE) when the source's first candidate lies in the root column

Phyrion's `recognize_low_root_candidate` and `recognize_highest_root_candidate_low`, with the last
record kept: the copy's search runs from its first candidate to a last record `z'` whose father is
the copy's father, the copy keeps the source value (fixed father) and `v(blocker) ≤ v(z')`.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

namespace AnySourceBlockerPacket

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start result : Mountain} {references : List Ref}
  {sourceU sourceParent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references sourceU sourceParent result)

private theorem path_first' {F : Frame} {source target : F.Node}
    (path : ParentPath F source target) (hNe : source ≠ target) :
    ∃ next, F.P source = some next ∧ ParentPath F next target := by
  cases path with
  | refl _ => exact (hNe rfl).elim
  | cons hParent tail => exact ⟨_, hParent, tail⟩

/-- The common conclusion of the (TIE) cases with a fixed father. -/
def TieAt (G : Frame) (u parent : G.Node) (sourceValue blockerValue : Nat) (z' : G.Node)
    (D : Mountain) : Prop :=
  G.P z' = some parent ∧ G.value u = sourceValue ∧ blockerValue ≤ G.value z' ∧
    (G.value u = G.value z' →
      findParentAux D (G.value u + 1) u.1.val (Frame.ref u) = .ok (Frame.ref z')) ∧
    (G.value u ≠ G.value z' →
      ∀ (r : Ref) (rc : Cell),
        findParentAux D (G.value u + 1) u.1.val (Frame.ref u) = .ok r →
        cellAt D r = .ok rc → rc.value ≠ G.value u)

theorem tieAt_of_record (hLast : 1 < last) {copies : Nat}
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hParentFixed : sourceParent.1.val < p.root.column)
    {q z' : (Frame.ofMountain result).Node}
    (hQ : (Frame.ofMountain result).Q packet.pair.u = some q)
    (path : ParentPath (Frame.ofMountain result) q z')
    (hPz : (Frame.ofMountain result).P z' = some packet.pair.parent)
    (hle : (Frame.ofMountain p.reduced).value packet.blocker ≤ (Frame.ofMountain result).value z') :
    TieAt (Frame.ofMountain result) packet.pair.u packet.pair.parent
      ((Frame.ofMountain p.reduced).value sourceU) ((Frame.ofMountain p.reduced).value packet.blocker)
      z' result := by
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hPu : (Frame.ofMountain result).P packet.pair.u = some packet.pair.parent := by
    rw [← expandDiagram_rawParent_eq_P hLegal hRun packet.pair.u_real]
    exact packet.pair.u_parent
  have hValue : (Frame.ofMountain result).value packet.pair.u =
      (Frame.ofMountain p.reduced).value sourceU :=
    (congrArg Cell.value packet.pair.u_cell).trans
      (packet.pair.uCopy.value_of_fixed_parent_expansion hLast hLegal hRun packet.source_parent
        hParentFixed)
  have hle' : (Frame.ofMountain result).value packet.pair.u ≤ (Frame.ofMountain result).value z' := by
    rw [hValue]; exact packet.source_value.trans hle
  obtain ⟨hE, hN⟩ := WyPto.Tie.eqAt_of_pair hValid.toOrdered packet.pair.u_real hPu hPz hQ path hle'
  exact ⟨hPz, hValue, hle, hE, hN⟩

theorem low_root_candidate_eq
    (hLast : 1 < last) {copies startCopies : Nat} (hCopies : 0 < copies)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hStartRun : (forIn (List.range startCopies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    (hRoot : packet.candidate.1.val = p.root.column)
    (hBefore : packet.candidate.2.val < p.root.index)
    (hKnown : ∀ (node father : (Frame.ofMountain result).Node),
      node.1.val < start.size → Real node →
      (Frame.ofMountain result).rawParent node = some father →
        (Frame.ofMountain result).P node = some father) :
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
  have hZLe : packet.blocker.1.val ≤ p.root.column :=
    (packet.source_path.column_le hNormal.toOrdered).trans_eq hRoot
  have hParentFixed : sourceParent.1.val < p.root.column :=
    (Frame.P_column_lt hNormal.toOrdered packet.source_last_parent).trans_le hZLe
  obtain ⟨u, q, original, hURef, hQ, hOriginalRef, _, hQPath⟩ :=
    packet.pair.uCopy.candidate_low_root_path hLast hValid hStartRun hKnown
      packet.source_parent hParentFixed packet.source_candidate hRoot hBefore
  have heU : u = packet.pair.u := Executable.ref_injective G (hURef.trans packet.pair.u_ref.symm)
  subst u
  have heOriginal : original = hPreserved.mapNode packet.candidate := Executable.ref_injective G
    (hOriginalRef.trans (hPreserved.mapNode_ref packet.candidate).symm)
  rw [heOriginal] at hQPath
  have hZRef : Frame.ref packet.pair.z = Frame.ref packet.blocker := by
    rcases packet.pair.z_origin with ⟨_, hRef, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (not_lt_of_ge hZLe hRight)
  have hParentRef : Frame.ref packet.pair.parent = Frame.ref sourceParent := by
    rcases packet.pair.parent_origin with ⟨_, hRef, _⟩ | ⟨hRootParent, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (ne_of_lt hParentFixed hRootParent)
    · exact False.elim (not_lt_of_ge hParentFixed.le hRight)
  have heZ : hPreserved.mapNode packet.blocker = packet.pair.z :=
    Executable.ref_injective G ((hPreserved.mapNode_ref packet.blocker).trans hZRef.symm)
  have heParent : hPreserved.mapNode sourceParent = packet.pair.parent :=
    Executable.ref_injective G ((hPreserved.mapNode_ref sourceParent).trans hParentRef.symm)
  have hPath := hPreserved.mapNode_parentPath hNormal.toOrdered hValid.toOrdered packet.source_path
  rw [heZ] at hPath
  have hLastParent := hPreserved.mapNode_P hNormal.toOrdered hValid.toOrdered packet.source_last_parent
  rw [heZ, heParent] at hLastParent
  refine ⟨packet.pair.z, hZRef, packet.tieAt_of_record hLast hRun hParentFixed hQ
    (hQPath.trans hPath) hLastParent ?_⟩
  rw [← heZ, show G.value (hPreserved.mapNode packet.blocker) =
    (Frame.ofMountain p.reduced).value packet.blocker from
      congrArg Cell.value (hPreserved.mapNode_cell packet.blocker)]

theorem highest_root_candidate_eq
    (hLast : 1 < last) {copies startCopies : Nat} (hCopies : 0 < copies)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hStartRun : (forIn (List.range startCopies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    (hRoot : Frame.ref packet.candidate = p.root)
    (hSourceLow : (Frame.ofMountain p.reduced).height sourceU < p.lastTop.row)
    (hKnown : ∀ (node father : (Frame.ofMountain result).Node),
      node.1.val < start.size → Real node →
      (Frame.ofMountain result).rawParent node = some father →
        (Frame.ofMountain result).P node = some father) :
    ∃ z' : (Frame.ofMountain result).Node,
      (packet.candidate = packet.blocker ∨ Frame.ref z' = Frame.ref packet.blocker) ∧
      TieAt (Frame.ofMountain result) packet.pair.u packet.pair.parent
        ((Frame.ofMountain p.reduced).value sourceU)
        ((Frame.ofMountain p.reduced).value packet.blocker) z' result := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hLegal := build_success_legal p.initial_build
  have hNormal := build_normal_of_success p.reduced_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hPreserved := p.expandDiagram_reduced_preserved hLast hCopies hRun
  have hRootColumn : packet.candidate.1.val = p.root.column := congrArg Ref.column hRoot
  have hZLe : packet.blocker.1.val ≤ p.root.column :=
    (packet.source_path.column_le hNormal.toOrdered).trans_eq hRootColumn
  have hParentFixed : sourceParent.1.val < p.root.column :=
    (Frame.P_column_lt hNormal.toOrdered packet.source_last_parent).trans_le hZLe
  have hUValue : 1 < F.value sourceU := by
    have hp := P_value hNormal.toOrdered packet.source_parent
    dsimp [F]
    omega
  have hCandidateLarge : 1 < F.value packet.candidate :=
    (hUValue.trans_le packet.source_value).trans_le (packet.source_path.value_le hNormal.toOrdered)
  obtain ⟨qParent, hQParent⟩ := hNormal.parent_exists hCandidateLarge
  obtain ⟨u, q, original, z, hURef, hQ, hOriginalRef, _, hPath, hLastEdge, hBarrier⟩ :=
    packet.pair.uCopy.candidate_highest_root_records hLast hValid hStartRun hKnown
      packet.source_parent hParentFixed packet.source_candidate hRoot hQParent hSourceLow
  have heU : u = packet.pair.u := Executable.ref_injective G (hURef.trans packet.pair.u_ref.symm)
  subst u
  have heOriginal : original = hPreserved.mapNode qParent := Executable.ref_injective G
    (hOriginalRef.trans (hPreserved.mapNode_ref qParent).symm)
  rw [heOriginal] at hLastEdge
  have hParentRef : Frame.ref packet.pair.parent = Frame.ref sourceParent := by
    rcases packet.pair.parent_origin with ⟨_, hRef, _⟩ | ⟨hRootParent, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (ne_of_lt hParentFixed hRootParent)
    · exact False.elim (not_lt_of_ge hParentFixed.le hRight)
  have heParent : hPreserved.mapNode sourceParent = packet.pair.parent :=
    Executable.ref_injective G ((hPreserved.mapNode_ref sourceParent).trans hParentRef.symm)
  by_cases hSame : packet.candidate = packet.blocker
  · have hRootP : F.P packet.candidate = some sourceParent := hSame ▸ packet.source_last_parent
    have heQParent : qParent = sourceParent := Option.some.inj (hQParent.symm.trans hRootP)
    rw [heQParent, heParent] at hLastEdge
    refine ⟨_, Or.inl hSame, packet.tieAt_of_record hLast hRun hParentFixed hQ hPath hLastEdge ?_⟩
    exact hSame ▸ hBarrier
  · have hTail : ParentPath F qParent packet.blocker := by
      obtain ⟨next, edge, tail⟩ := path_first' packet.source_path hSame
      have he : next = qParent := Option.some.inj (edge.symm.trans hQParent)
      exact he ▸ tail
    have hZRef : Frame.ref packet.pair.z = Frame.ref packet.blocker := by
      rcases packet.pair.z_origin with ⟨_, hRef, _⟩ | ⟨hRight, _⟩
      · exact hRef
      · exact False.elim (not_lt_of_ge hZLe hRight)
    have heZ : hPreserved.mapNode packet.blocker = packet.pair.z :=
      Executable.ref_injective G ((hPreserved.mapNode_ref packet.blocker).trans hZRef.symm)
    have hTailMapped := hPreserved.mapNode_parentPath hNormal.toOrdered hValid.toOrdered hTail
    rw [heZ] at hTailMapped
    have hLastP := hPreserved.mapNode_P hNormal.toOrdered hValid.toOrdered packet.source_last_parent
    rw [heZ, heParent] at hLastP
    refine ⟨packet.pair.z, Or.inr hZRef, packet.tieAt_of_record hLast hRun hParentFixed hQ
      (hPath.trans (.cons hLastEdge hTailMapped)) hLastP ?_⟩
    rw [← heZ, show G.value (hPreserved.mapNode packet.blocker) = F.value packet.blocker from
      congrArg Cell.value (hPreserved.mapNode_cell packet.blocker)]

end AnySourceBlockerPacket
end OmegaY.Expansion

#print axioms OmegaY.Expansion.AnySourceBlockerPacket.tieAt_of_record
#print axioms OmegaY.Expansion.AnySourceBlockerPacket.low_root_candidate_eq
#print axioms OmegaY.Expansion.AnySourceBlockerPacket.highest_root_candidate_eq
