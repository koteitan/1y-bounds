/-
Adapted from Phyrion, WO-PTO-Lean, revision e198ad45ffc3c8cc697eee354471cd58da20998b (Apache-2.0):
the proofs of `AnySourceBlockerPacket.source_full_depth_word`
(OmegaY/Expansion/ActualCommonParentWordStart.lean), `DynamicBlockState.actual_copied_blocker_word`
(OmegaY/Expansion/ActualCopiedBlockerWord.lean), `AnySourceBlockerPacket.preserved_barrier_of_word`
(OmegaY/Expansion/PreservedCopiedBarrier.lean) and `DynamicBlockState.preserved_copied_blocker_barrier`
(OmegaY/Expansion/FinalActualBlockerValue.lean).
Changes: each is restated for the equality and the strict comparison (Phyrion's versions state only
the non-strict one), and the last one is turned into two equivalences; renamed.
-/
import OmegaY.Expansion.FinalActualBlockerValue
import WyPto.Tie.SourceStrict

/-!
# A copied last blocker keeps `=` and `<` with the current node

For a source node `u` whose last blocker `z` (the last record of its parent
search) is copied, Phyrion proves that the target values satisfy
`value u ≤ value z`. The same chain of lemmas — the source word, the copied
depth-word transport, the word start at the common upper row, the retained
row and the target comparison — carries the equality and the strict
comparison as well, because every link states all three. This is the
comparison (C) of notes/13-tie.md for a copied blocker.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame ZeroY ZeroY.Forest

set_option maxHeartbeats 1600000

namespace AnySourceBlockerPacket

section Source

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start result : Mountain} {references : List Ref}
  {sourceU sourceParent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references sourceU sourceParent result)

/-- The full-width source word decides `=` and `<` of the source values. -/
theorem source_full_depth_word_all :
    let F := Frame.ofMountain p.reduced
    let hN := build_normal_of_success p.reduced_build
    let hWidth := (Nat.zero_le sourceU.1.val).trans_lt sourceU.1.isLt
    let full := F.frontierForests (bottomCandidateMap (p.reduced.size - 1))
      (eventFrontierNat hN.toOrdered hWidth) (p.reduced.size - 1)
    ∃ previous, previous < F.lastEvent ∧ F.eventCut (previous + 1) = F.height packet.sourceUUpper ∧
      eventFrontier hN.toOrdered previous sourceU.1 = sourceU ∧
      eventFrontier hN.toOrdered previous packet.blocker.1 = packet.blocker ∧
      F.P (eventFrontier hN.toOrdered previous sourceU.1) =
        F.P (eventFrontier hN.toOrdered previous packet.blocker.1) ∧
      (Forests.DepthWordEq full (previous + 1) F.lastEvent sourceU.1.val packet.blocker.1.val ↔
        F.value sourceU = F.value packet.blocker) ∧
      (Forests.DepthWordLt full (previous + 1) F.lastEvent sourceU.1.val packet.blocker.1.val ↔
        F.value sourceU < F.value packet.blocker) := by
  have hNormal := build_normal_of_success p.reduced_build
  have hWidth : 0 < p.reduced.size := (Nat.zero_le sourceU.1.val).trans_lt sourceU.1.isLt
  obtain ⟨uUpper, previous, hUpper, hPrevious, _, hCut0, _, _, _, _, hLtV, hEqV, _⟩ :=
    build_common_parent_upper_depthWord_all p.reduced_build hWidth sourceU.1.isLt le_rfl
      packet.blocker_before.le packet.source_parent packet.source_last_parent packet.source_z_upper
      packet.source_lower packet.source_overlap
  have he : uUpper = packet.sourceUUpper := Option.some.inj (hUpper.symm.trans packet.source_u_upper)
  have hCut : (Frame.ofMountain p.reduced).eventCut (previous + 1) =
      (Frame.ofMountain p.reduced).height packet.sourceUUpper := he ▸ hCut0
  have hUFront := (eventFrontier_pair_of_upper_cut hNormal.toOrdered hPrevious packet.source_u_upper hCut).1
  have hZFront := (eventFrontier_pair_of_upper_cut hNormal.toOrdered hPrevious packet.source_z_upper
    (hCut.trans packet.source_upper_height)).1
  have hBounds := Frame.depthWord_bound_iff hNormal.toOrdered hWidth
    (bottomCandidateMap sourceU.1.val) (bottomCandidateMap (p.reduced.size - 1))
    (start := previous + 1) (finish := (Frame.ofMountain p.reduced).lastEvent)
    sourceU.1.isLt le_rfl packet.blocker_before.le
  refine ⟨previous, hPrevious, hCut, hUFront, hZFront, ?_, hBounds.1.symm.trans hEqV,
    hBounds.2.1.symm.trans hLtV⟩
  rw [hUFront, hZFront]
  exact packet.source_parent.trans packet.source_last_parent.symm

end Source

section Preserved

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start ambient result : Mountain} {references : List Ref}
  {sourceU sourceParent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references sourceU sourceParent ambient)
  (preserved : PreservesColumns ambient result)

/-- From an executed prefix word to `=` and `<` of the final values. -/
theorem preserved_comparison_of_word_all
    (hAmbient : (Frame.ofMountain ambient).Ordered)
    (hSourceWidth : 0 < ambient.size)
    {input : List Nat} (hLegal : Canonical.Legal input) {copies : Nat}
    (hRun : expandDiagram input copies = .ok result)
    (hLeft : ∀ (node father : (Frame.ofMountain result).Node),
      node.1.val < (packet.extend preserved).pair.u.1.val → Real node →
      (Frame.ofMountain result).rawParent node = some father →
        (Frame.ofMountain result).P node = some father)
    (hHigher : ∀ (node father : (Frame.ofMountain result).Node),
      node.1 = (packet.extend preserved).pair.u.1 →
      (Frame.ofMountain result).height (packet.extend preserved).pair.u < (Frame.ofMountain result).height node →
      Real node → (Frame.ofMountain result).rawParent node = some father →
        (Frame.ofMountain result).P node = some father) :
    (Forests.DepthWordEq
      ((Frame.ofMountain ambient).frontierForests (bottomCandidateMap (ambient.size - 1))
        (eventFrontierNat hAmbient hSourceWidth) (ambient.size - 1))
      ((Frame.ofMountain ambient).highEventStart ((Frame.ofMountain ambient).height packet.pair.uUpper))
      (Frame.ofMountain ambient).lastEvent packet.pair.u.1.val packet.pair.z.1.val →
      (Frame.ofMountain result).value (packet.extend preserved).pair.u =
        (Frame.ofMountain result).value (packet.extend preserved).pair.z) ∧
    (Forests.DepthWordLt
      ((Frame.ofMountain ambient).frontierForests (bottomCandidateMap (ambient.size - 1))
        (eventFrontierNat hAmbient hSourceWidth) (ambient.size - 1))
      ((Frame.ofMountain ambient).highEventStart ((Frame.ofMountain ambient).height packet.pair.uUpper))
      (Frame.ofMountain ambient).lastEvent packet.pair.u.1.val packet.pair.z.1.val →
      (Frame.ofMountain result).value (packet.extend preserved).pair.u <
        (Frame.ofMountain result).value (packet.extend preserved).pair.z) := by
  let comparison := packet.extend preserved
  let T := Frame.ofMountain result
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hWidth : 0 < result.size := (Nat.zero_le comparison.pair.u.1.val).trans_lt comparison.pair.u.1.isLt
  have hUpperReal : Real packet.pair.uUpper := upper_real packet.pair.u_upper
  have hThreshold := real_height_mem_eventCuts hAmbient hUpperReal
  have hRetained := preserved.depth_words_at_retained_row hAmbient hValid.toOrdered
    hSourceWidth hWidth hThreshold packet.pair.u.1.isLt packet.pair.z.1.isLt
  have hUColumn : comparison.pair.u.1.val = packet.pair.u.1.val := preserved.mapNode_column packet.pair.u
  have hZColumn : comparison.pair.z.1.val = packet.pair.z.1.val := preserved.mapNode_column packet.pair.z
  have hUpperRow : T.height comparison.pair.uUpper = (Frame.ofMountain ambient).height packet.pair.uUpper :=
    preserved.mapNode_height packet.pair.uUpper
  obtain ⟨event, hEnd, hCut, _, _, _, _, _, hLtC, hEqC, _⟩ :=
    expandDiagram_common_raw_parent_depthWord hLegal hRun comparison.pair.u_real comparison.pair.z_real
      comparison.pair.z_column comparison.pair.u_parent comparison.pair.z_parent comparison.pair.u_upper
      comparison.pair.z_upper comparison.pair.upper_height hLeft hHigher
      (bottomCandidateMap comparison.pair.u.1.val)
  have hStart : T.highEventStart ((Frame.ofMountain ambient).height packet.pair.uUpper) = event + 1 := by
    rw [← hUpperRow, ← hCut]
    exact T.highEventStart_eventCut (Nat.succ_le_of_lt hEnd)
  have hBounds := Frame.depthWord_bound_iff hValid.toOrdered hWidth
    (bottomCandidateMap comparison.pair.u.1.val) (bottomCandidateMap (result.size - 1))
    (start := event + 1) (finish := T.lastEvent) comparison.pair.u.1.isLt le_rfl comparison.pair.z_column
  refine ⟨fun hWord => ?_, fun hWord => ?_⟩
  · have hTransport := hRetained.1.mpr hWord
    rw [hStart, ← hUColumn, ← hZColumn] at hTransport
    exact hEqC.mp (hBounds.1.mpr hTransport)
  · have hTransport := hRetained.2.1.mpr hWord
    rw [hStart, ← hUColumn, ← hZColumn] at hTransport
    exact hLtC.mp (hBounds.2.1.mpr hTransport)

end Preserved

end AnySourceBlockerPacket

private theorem contourCut_eq_of_source_eq'
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {block : Nat} {start result : Mountain} {references : List Ref}
    {left right : (Frame.ofMountain p.reduced).Node}
    (leftCopy : EffectiveCopyOccurrence p block start references left result)
    (rightCopy : EffectiveCopyOccurrence p block start references right result)
    (hSource : left = right) (cut : Row) :
    leftCopy.contourCut cut = rightCopy.contourCut cut := by
  cases hSource
  exact leftCopy.contourCut_unique rightCopy cut

/-- The complete actual word for a copied source blocker, for `=` and `<`. -/
theorem DynamicBlockState.actual_copied_blocker_word_all
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {block copies next : Nat} {start ambient : Mountain} {references : List Ref}
    (s : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) (hLast : 1 < last)
    (hStartRun : (forIn (List.range copies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    {sourceU sourceParent : (Frame.ofMountain p.reduced).Node}
    (packet : AnySourceBlockerPacket p block start references sourceU sourceParent ambient)
    (hBefore : sourceU.1.val < next)
    (hBlockerRight : p.root.column < packet.blocker.1.val)
    (hKnown : ∀ (node parent : (Frame.ofMountain ambient).Node),
      node.1.val < start.size → Real node →
      (Frame.ofMountain ambient).rawParent node = some parent →
        (Frame.ofMountain ambient).P node = some parent) :
    let T := Frame.ofMountain ambient
    let hWidth := (Nat.zero_le packet.pair.u.1.val).trans_lt packet.pair.u.1.isLt
    let full := T.frontierForests (bottomCandidateMap (ambient.size - 1))
      (eventFrontierNat s.ambient_valid.toOrdered hWidth) (ambient.size - 1)
    ((Frame.ofMountain p.reduced).value sourceU = (Frame.ofMountain p.reduced).value packet.blocker →
      Forests.DepthWordEq full (T.highEventStart (T.height packet.pair.uUpper))
        T.lastEvent packet.pair.u.1.val packet.pair.z.1.val) ∧
    ((Frame.ofMountain p.reduced).value sourceU < (Frame.ofMountain p.reduced).value packet.blocker →
      Forests.DepthWordLt full (T.highEventStart (T.height packet.pair.uUpper))
        T.lastEvent packet.pair.u.1.val packet.pair.z.1.val) := by
  let F := Frame.ofMountain p.reduced
  let T := Frame.ofMountain ambient
  have hSourceWidth : 0 < p.reduced.size := (Nat.zero_le sourceU.1.val).trans_lt sourceU.1.isLt
  have hTargetWidth : 0 < ambient.size := (Nat.zero_le packet.pair.u.1.val).trans_lt packet.pair.u.1.isLt
  have hURight : p.root.column < sourceU.1.val := packet.pair.uCopy.state.next_lower
  have hZBefore : packet.blocker.1.val < next := packet.blocker_before.trans hBefore
  obtain ⟨zCopy, hZRef, _⟩ : ∃ zCopy : EffectiveCopyOccurrence p block start references packet.blocker ambient,
      Frame.ref packet.pair.z = zCopy.outputRef ∧ T.cell packet.pair.z = zCopy.read.outputCell := by
    rcases packet.pair.z_origin with hFixed | hCopied
    · exact False.elim ((not_lt_of_ge hFixed.1) hBlockerRight)
    · exact hCopied.2
  obtain ⟨previous, hPrevious, _, hUFront, hZFront, hCommon, hSrcEq, hSrcLt⟩ :=
    packet.source_full_depth_word_all
  let leftCopies := s.eventCopies history hLast sourceU.1 hURight hBefore
  let rightCopies := s.eventCopies history hLast packet.blocker.1 hBlockerRight hZBefore
  obtain ⟨floor, hEqT, hLtT, _⟩ := s.actual_copied_depth_word_transport history hLast hStartRun
    hSourceWidth hTargetWidth sourceU.1 packet.blocker.1 hURight hBlockerRight hBefore hZBefore
    packet.blocker_before.le hPrevious.le hCommon hKnown
  have hJoint : jointEventCut leftCopies rightCopies previous =
      max (packet.pair.uCopy.contourCut (F.eventCut previous)) (zCopy.contourCut (F.eventCut previous)) := by
    unfold jointEventCut
    rw [contourCut_eq_of_source_eq' (leftCopies previous) packet.pair.uCopy hUFront,
      contourCut_eq_of_source_eq' (rightCopies previous) zCopy hZFront]
  let pairFloor : EventCutFloor T
      (max (packet.pair.uCopy.contourCut (F.eventCut previous)) (zCopy.contourCut (F.eventCut previous))) :=
    { event := floor.event
      event_end := floor.event_end
      below := by simpa only [← hJoint] using floor.below
      maximal := by
        intro row hMem hRow
        exact floor.maximal row hMem (hRow.trans_eq hJoint.symm) }
  obtain ⟨upperPrevious, hUpperPrevious, hUpperCut, _, _⟩ :=
    Frame.upper_at_positive_event s.ambient_valid.toOrdered packet.pair.u_real packet.pair.u_upper
  have hUpperRef : Frame.ref packet.pair.uUpper =
      ⟨packet.pair.uCopy.outputRef.column, packet.pair.uCopy.outputRef.index + 1⟩ := by
    have hSpec := Frame.upper_spec packet.pair.u_upper
    have hUColumn := congrArg Ref.column packet.pair.u_ref
    have hUIndex := congrArg Ref.index packet.pair.u_ref
    exact congrArg₂ Ref.mk ((congrArg Fin.val hSpec.1).trans hUColumn)
      (hSpec.2.trans (congrArg (fun index => index + 1) hUIndex))
  have hUpperRead : Canonical.cellAt ambient
      ⟨packet.pair.uCopy.outputRef.column, packet.pair.uCopy.outputRef.index + 1⟩ =
      .ok (T.cell packet.pair.uUpper) := by
    rw [← hUpperRef]
    exact Canonical.cellAt_of_frame_node ambient packet.pair.uUpper
  have hStarts := s.common_parent_word_start_iff history hLast hStartRun hBefore hZBefore
    packet.blocker_before.le packet.pair.uCopy zCopy hSourceWidth hTargetWidth
    packet.source_parent packet.source_last_parent packet.source_u_upper packet.source_z_upper
    (F.eventCut_one_le previous) hUFront hZFront pairFloor
    (Nat.succ_le_of_lt hUpperPrevious) hUpperRead hUpperCut
  have hUColumn : packet.pair.u.1.val = packet.pair.uCopy.outputRef.column :=
    congrArg Ref.column packet.pair.u_ref
  have hZColumn : packet.pair.z.1.val = zCopy.outputRef.column := congrArg Ref.column hZRef
  have hBounds := Frame.depthWord_bound_iff s.ambient_valid.toOrdered hTargetWidth
    (bottomCandidateMap packet.pair.uCopy.outputRef.column) (bottomCandidateMap (ambient.size - 1))
    (start := upperPrevious + 1) (finish := T.lastEvent)
    (show packet.pair.uCopy.outputRef.column < T.width by rw [← hUColumn]; exact packet.pair.u.1.isLt)
    le_rfl (show zCopy.outputRef.column ≤ packet.pair.uCopy.outputRef.column by
      rw [← hUColumn, ← hZColumn]; exact packet.pair.z_column)
  have hStart : T.highEventStart (T.height packet.pair.uUpper) = upperPrevious + 1 := by
    rw [← hUpperCut]
    exact T.highEventStart_eventCut (Nat.succ_le_of_lt hUpperPrevious)
  refine ⟨fun hValue => ?_, fun hValue => ?_⟩
  · have hTargetWord := hEqT (hSrcEq.mpr hValue)
    have hOutputWord : Forests.DepthWordEq
        (T.frontierForests (bottomCandidateMap (ambient.size - 1))
          (eventFrontierNat s.ambient_valid.toOrdered hTargetWidth) (ambient.size - 1))
        (pairFloor.event + 1) T.lastEvent packet.pair.uCopy.outputRef.column zCopy.outputRef.column := by
      simpa only [pairFloor, packet.pair.uCopy.source_column, zCopy.source_column] using hTargetWord
    have hFullWord := hBounds.1.mp (hStarts.2.1.mp hOutputWord)
    change Forests.DepthWordEq
      (T.frontierForests (bottomCandidateMap (ambient.size - 1))
        (eventFrontierNat s.ambient_valid.toOrdered hTargetWidth) (ambient.size - 1))
      (T.highEventStart (T.height packet.pair.uUpper)) T.lastEvent packet.pair.u.1.val packet.pair.z.1.val
    rw [hStart, hUColumn, hZColumn]
    exact hFullWord
  · have hTargetWord := hLtT (hSrcLt.mpr hValue)
    have hOutputWord : Forests.DepthWordLt
        (T.frontierForests (bottomCandidateMap (ambient.size - 1))
          (eventFrontierNat s.ambient_valid.toOrdered hTargetWidth) (ambient.size - 1))
        (pairFloor.event + 1) T.lastEvent packet.pair.uCopy.outputRef.column zCopy.outputRef.column := by
      simpa only [pairFloor, packet.pair.uCopy.source_column, zCopy.source_column] using hTargetWord
    have hFullWord := hBounds.2.1.mp (hStarts.2.2.1.mp hOutputWord)
    change Forests.DepthWordLt
      (T.frontierForests (bottomCandidateMap (ambient.size - 1))
        (eventFrontierNat s.ambient_valid.toOrdered hTargetWidth) (ambient.size - 1))
      (T.highEventStart (T.height packet.pair.uUpper)) T.lastEvent packet.pair.u.1.val packet.pair.z.1.val
    rw [hStart, hUColumn, hZColumn]
    exact hFullWord

section Actual

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block previousCopies next : Nat} {start ambient result : Mountain} {references : List Ref}
  (s : DynamicBlockState p block start references next ambient)
  (history : CopyRunHistory p block start references next ambient) (hLast : 1 < last)
  (hStartRun : (forIn (List.range previousCopies) p.reduced (fun block mountain => do
    let next ← copyBlock mountain p.marked p.boundaries p.root.column
      (p.initial.size - 1 - p.root.column) (block + 1)
    pure (.yield next)) : Result Mountain) = .ok start)
  {sourceU sourceParent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references sourceU sourceParent ambient)
  (hBefore : sourceU.1.val < next) (preserved : PreservesColumns ambient result)
  {input : List Nat} (hLegal : Canonical.Legal input) {copies : Nat}
  (hRun : expandDiagram input copies = .ok result)
  (hLeft : ∀ (node father : (Frame.ofMountain result).Node),
    node.1.val < (packet.extend preserved).pair.u.1.val → Real node →
    (Frame.ofMountain result).rawParent node = some father →
      (Frame.ofMountain result).P node = some father)
  (hHigher : ∀ (node father : (Frame.ofMountain result).Node),
    node.1 = (packet.extend preserved).pair.u.1 →
    (Frame.ofMountain result).height (packet.extend preserved).pair.u < (Frame.ofMountain result).height node →
    Real node → (Frame.ofMountain result).rawParent node = some father →
      (Frame.ofMountain result).P node = some father)

include s history hLast hStartRun hBefore hLegal hRun hLeft hHigher

/-- (C) for a copied last blocker: the final output keeps `=` and `<`
between the current node and its last blocker. -/
theorem DynamicBlockState.preserved_copied_blocker_comparison
    (hBlockerRight : p.root.column < packet.blocker.1.val) :
    ((Frame.ofMountain result).value (packet.extend preserved).pair.u =
        (Frame.ofMountain result).value (packet.extend preserved).pair.z ↔
      (Frame.ofMountain p.reduced).value sourceU = (Frame.ofMountain p.reduced).value packet.blocker) ∧
    ((Frame.ofMountain result).value (packet.extend preserved).pair.u <
        (Frame.ofMountain result).value (packet.extend preserved).pair.z ↔
      (Frame.ofMountain p.reduced).value sourceU < (Frame.ofMountain p.reduced).value packet.blocker) := by
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hWidth : 0 < ambient.size := (Nat.zero_le packet.pair.u.1.val).trans_lt packet.pair.u.1.isLt
  have hUColumn : packet.pair.u.1.val = sourceU.1.val + block * (p.reduced.size - 1 - p.root.column) :=
    (congrArg Ref.column packet.pair.u_ref).trans packet.pair.uCopy.source_column
  have hPrefix : start.size ≤ (packet.extend preserved).pair.u.1.val := by
    change start.size ≤ (preserved.mapNode packet.pair.u).1.val
    rw [preserved.mapNode_column, hUColumn, s.start_size]
    have hRight := packet.pair.uCopy.state.next_lower
    omega
  have hKnown : ∀ (node father : (Frame.ofMountain ambient).Node),
      node.1.val < start.size → Real node →
      (Frame.ofMountain ambient).rawParent node = some father →
        (Frame.ofMountain ambient).P node = some father := by
    intro node father hColumn hReal hRaw
    have hMapped := hLeft (preserved.mapNode node) (preserved.mapNode father)
      (by rw [preserved.mapNode_column]; exact hColumn.trans_le hPrefix)
      (preserved.mapNode_real hReal) (preserved.mapNode_rawParent hRaw)
    apply (Executable.findParent_ref_iff s.ambient_valid.toOrdered node father).mp
    rw [← preserved.findParent node.1.isLt]
    simpa only [preserved.mapNode_ref] using
      (Executable.findParent_ref_iff hValid.toOrdered _ _).mpr hMapped
  obtain ⟨hWordEq, hWordLt⟩ :=
    s.actual_copied_blocker_word_all history hLast hStartRun packet hBefore hBlockerRight hKnown
  obtain ⟨hValEq, hValLt⟩ := packet.preserved_comparison_of_word_all preserved s.ambient_valid.toOrdered
    hWidth hLegal hRun hLeft hHigher
  have hSource := packet.source_value
  constructor
  · constructor
    · intro hTarget
      by_contra hNe
      have hLess := hValLt (hWordLt (lt_of_le_of_ne hSource hNe))
      omega
    · intro hEq
      exact hValEq (hWordEq hEq)
  · constructor
    · intro hTarget
      by_contra hNotLt
      have hEq : (Frame.ofMountain p.reduced).value sourceU = (Frame.ofMountain p.reduced).value packet.blocker :=
        le_antisymm hSource (not_lt.mp hNotLt)
      have hSame := hValEq (hWordEq hEq)
      omega
    · intro hLt
      exact hValLt (hWordLt hLt)

/-- (C) for every last blocker: the final output keeps `=` and `<`
between the current node and its last blocker. A blocker in or left of the
root column has its father strictly left of the root column, where
Phyrion's `comparison_of_fixed_parent` applies. -/
theorem DynamicBlockState.preserved_blocker_comparison :
    ((Frame.ofMountain result).value (packet.extend preserved).pair.u =
        (Frame.ofMountain result).value (packet.extend preserved).pair.z ↔
      (Frame.ofMountain p.reduced).value sourceU = (Frame.ofMountain p.reduced).value packet.blocker) ∧
    ((Frame.ofMountain result).value (packet.extend preserved).pair.u <
        (Frame.ofMountain result).value (packet.extend preserved).pair.z ↔
      (Frame.ofMountain p.reduced).value sourceU < (Frame.ofMountain p.reduced).value packet.blocker) := by
  by_cases hBlockerRight : p.root.column < packet.blocker.1.val
  · exact s.preserved_copied_blocker_comparison history hLast hStartRun packet hBefore preserved
      hLegal hRun hLeft hHigher hBlockerRight
  · have hFixed : sourceParent.1.val < p.root.column :=
      (P_column_lt (build_normal_of_success p.reduced_build).toOrdered
        packet.source_last_parent).trans_le (le_of_not_gt hBlockerRight)
    obtain ⟨_, hLt, hEq⟩ := (packet.extend preserved).pair.comparison_of_fixed_parent hLast hLegal hRun
      packet.source_parent packet.source_last_parent hFixed
    exact ⟨hEq, hLt⟩

end Actual

end OmegaY.Expansion
