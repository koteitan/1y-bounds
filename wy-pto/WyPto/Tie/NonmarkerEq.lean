import WyPto.Tie.CopiedStrict
import WyPto.Total.EqAtFrame
import OmegaY.Expansion.ActualNonmarkerCopiedRecognition
import OmegaY.Expansion.FixedCopiedBlockerCases
import OmegaY.Expansion.FixedCrossingRootCases

/-!
# (TIE) for a copied node whose source is unmarked with its father right of the root column

For a copied node `u` of the final expansion whose source `m` is not a marker, has its father
strictly right of the root column and is not a direct child of its first candidate, the search
from `u` at threshold `v(u) + 1` meets the value `v(u)` exactly when the search from `m` in
`reduced` does, and then it stops at the copy of the last record of `m` (13-tie (R) and (C)).
This follows Phyrion's `ExecutedNodeCopy.nonmarker_right_recognition`, with (C) of
`CopiedStrict.lean` in place of the barrier, and the record lemmas of `EqAtFrame.lean`.
-/

namespace WyPto.Tie

open OmegaY OmegaY.Canonical OmegaY.Geometry OmegaY.Expansion

/-- The two cases of the last record, in one frame. -/
theorem eqAt_of_pair {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    {u z par c : (Frame.ofMountain M).Node} (hu : Frame.Real u)
    (hPu : (Frame.ofMountain M).P u = some par) (hPz : (Frame.ofMountain M).P z = some par)
    (hQ : (Frame.ofMountain M).Q u = some c) (path : Frame.ParentPath (Frame.ofMountain M) c z)
    (hle : (Frame.ofMountain M).value u ≤ (Frame.ofMountain M).value z) :
    ((Frame.ofMountain M).value u = (Frame.ofMountain M).value z →
      findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) =
        .ok (Frame.ref z)) ∧
    ((Frame.ofMountain M).value u ≠ (Frame.ofMountain M).value z →
      ∀ (r : Ref) (rc : Cell),
        findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) = .ok r →
        cellAt M r = .ok rc → rc.value ≠ (Frame.ofMountain M).value u) := by
  constructor
  · intro h
    exact WyPto.Chain.search_succ_of_record hF hPu hQ path hPz h.symm
  · intro h r rc hf hrc
    exact WyPto.Chain.no_eq_of_record hF hu hPu hQ path hPz (lt_of_le_of_ne hle h) hf hrc

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}

/-- **(TIE) for an unmarked source with its father right of the root column.** -/
theorem nonmarker_right_eq (execution : ExecutedNodeCopy origin) (hLast : 1 < last)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hNondirect : (Frame.ofMountain p.reduced).Q execution.source ≠ some parent)
    (hParentRight : p.root.column < parent.1.val)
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
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  rcases origin.after_state.recorded_nonmarker_last_blocker origin.after_history hLast
      hParent hParentRight hBefore (execution.unmarked_indices hUnmarked) with hDirect | hPacket
  · exact (hNondirect hDirect).elim
  obtain ⟨packet⟩ := hPacket
  let comparison := packet.extend origin.preserved
  let anyPacket := packet.toAnyRight hParentRight
  have hCurrent : comparison.pair.u = node := Executable.ref_injective _
    (comparison.pair.u_ref.trans ((comparison.pair.uCopy.unique execution.copy).1.trans hRef.symm))
  have hAnyCurrent : (anyPacket.extend origin.preserved).pair.u = node := hCurrent
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRaw : ∀ (current father : (Frame.ofMountain result).Node), Frame.Real current →
      (Frame.ofMountain result).rawParent current = some father →
        (Frame.ofMountain result).P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  obtain ⟨hCmpEq, hCmpLt⟩ := origin.after_state.preserved_blocker_comparison origin.after_history
    hLast origin.start_run anyPacket hBefore origin.preserved hLegal hRun
    (fun current father _ hReal h => hRaw current father hReal h)
    (fun current father _ _ hReal h => hRaw current father hReal h)
  have hZ : (anyPacket.extend origin.preserved).pair.z = comparison.pair.z := rfl
  rw [hAnyCurrent, hZ] at hCmpEq hCmpLt
  -- the first candidate of the copy and the copied record path
  obtain ⟨actual, candidate, hActualRef, hCandidateRef, hQ, _⟩ :=
    comparison.pair.uCopy.candidate_eq_nonmarker hLast hValid (execution.unmarked_indices hUnmarked)
      comparison.candidateCopy comparison.source_parent comparison.source_candidate hParentRight
  have he : actual = comparison.pair.u :=
    Executable.ref_injective _ (hActualRef.trans comparison.pair.u_ref.symm)
  rw [he, hCurrent] at hQ
  have hNodeReal : Frame.Real node := hCurrent ▸ comparison.pair.u_real
  have hQReal := Frame.Q_real hValid.toOrdered hNodeReal hQ
  have hQLeft := Frame.Q_column_lt hValid.toOrdered hQ
  have path := comparison.copied_record_path.toParentPath_of_recognition hValid.toOrdered
    (fun current father _ hReal h => hRaw current father hReal h)
    hCandidateRef comparison.pair.z_ref hQReal hQLeft
  have hPu : (Frame.ofMountain result).P node = some comparison.pair.parent := by
    have h := comparison.pair.u_parent
    rw [hCurrent] at h
    exact hRaw _ _ hNodeReal h
  have hPz : (Frame.ofMountain result).P comparison.pair.z = some comparison.pair.parent :=
    hRaw _ _ comparison.pair.z_real comparison.pair.z_parent
  have hle : (Frame.ofMountain result).value node ≤
      (Frame.ofMountain result).value comparison.pair.z := by
    rcases eq_or_lt_of_le comparison.source_value with h | h
    · exact le_of_eq (hCmpEq.mpr h)
    · exact le_of_lt (hCmpLt.mpr h)
  obtain ⟨hE, hN⟩ := eqAt_of_pair hValid.toOrdered hNodeReal hPu hPz hQ path hle
  refine ⟨comparison.blocker, comparison.pair.z,
    ⟨_, comparison.source_candidate, comparison.source_path⟩, comparison.source_last_parent,
    comparison.source_value, fun h => hE (hCmpEq.mpr h), fun h => hN (fun h' => h (hCmpEq.mp h'))⟩

/-- **(TIE) for an unmarked direct source.** If the first candidate of the source is its
father, the copy meets no node of its own value at threshold `v + 1`. -/
theorem nonmarker_direct_noeq (execution : ExecutedNodeCopy origin) (hLast : 1 < last)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hUnmarked : ¬ BucketMem p.marked execution.source.1.val (Frame.ref execution.source))
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hDirect : (Frame.ofMountain p.reduced).Q execution.source = some parent)
    (hRef : Frame.ref node = execution.copy.outputRef) :
    ∀ (r : Ref) (rc : Cell),
      findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val
        (Frame.ref node) = .ok r →
      cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value node := by
  intro r rc hf hrc
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  obtain ⟨old, father, hOldRef, _, hQ, _, hP⟩ :=
    origin.after_state.recorded_nonmarker_direct_parent_all origin.after_history hLast
      origin.start_run execution.local_copy hParent hDirect hBefore
      (execution.unmarked_indices hUnmarked)
  have hSame : origin.preserved.mapNode old = node := Executable.ref_injective _
    ((origin.preserved.mapNode_ref old).trans (hOldRef.trans hRef.symm))
  have hQ' := origin.preserved.mapNode_Q origin.after_state.ambient_valid.toOrdered
    hValid.toOrdered hQ
  have hP' := origin.preserved.mapNode_P origin.after_state.ambient_valid.toOrdered
    hValid.toOrdered hP
  rw [hSame] at hQ' hP'
  have hv := Frame.P_value hValid.toOrdered hP'
  have hHit : Frame.Hit (Frame.ofMountain result) ((Frame.ofMountain result).value node + 1)
      (origin.preserved.mapNode father) (origin.preserved.mapNode father) :=
    .here hv.1 (by omega)
  have hrun := hHit.run hValid.toOrdered node.1.val (Frame.Q_column_lt hValid.toOrdered hQ')
  have h := Executable.findParentAux_toOption hValid.toOrdered
    ((Frame.ofMountain result).value node + 1) node.1.val node
  rw [hf, hQ'] at h
  simp only [Except.toOption, Option.bind_some, hrun, Option.map_some, Option.some.injEq] at h
  have h1 := WyPto.Chain.cellAt_frame_node result (origin.preserved.mapNode father)
  rw [← h, hrc] at h1
  have hrc' := Except.ok.inj h1
  rw [hrc']
  exact Nat.ne_of_lt hv.2

/-- **(TIE) for a fixed father and a copied last record**, in the recorded state. -/
theorem fixed_copied_eq_state {block next previousCopies : Nat} {start ambient : Mountain}
    {references : List Ref}
    (s : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) (hLast : 1 < last)
    (hStartRun : (forIn (List.range previousCopies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    {source parent : (Frame.ofMountain p.reduced).Node}
    (packet : AnySourceBlockerPacket p block start references source parent ambient)
    (hBefore : source.1.val < next) (preserved : PreservesColumns ambient result)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hFixed : parent.1.val < p.root.column)
    (hBlockerRight : p.root.column < packet.blocker.1.val) :
    ((Frame.ofMountain p.reduced).value source = (Frame.ofMountain p.reduced).value packet.blocker →
      findParentAux result
        ((Frame.ofMountain result).value (packet.extend preserved).pair.u + 1)
        (packet.extend preserved).pair.u.1.val (Frame.ref (packet.extend preserved).pair.u) =
        .ok (Frame.ref (packet.extend preserved).pair.z)) ∧
    ((Frame.ofMountain p.reduced).value source ≠ (Frame.ofMountain p.reduced).value packet.blocker →
      ∀ (r : Ref) (rc : Cell),
        findParentAux result
          ((Frame.ofMountain result).value (packet.extend preserved).pair.u + 1)
          (packet.extend preserved).pair.u.1.val (Frame.ref (packet.extend preserved).pair.u) =
          .ok r →
        cellAt result r = .ok rc →
        rc.value ≠ (Frame.ofMountain result).value (packet.extend preserved).pair.u) := by
  let comparison := packet.extend preserved
  have hLegal := build_success_legal p.initial_build
  have hNormal := build_normal_of_success p.reduced_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRaw : ∀ (current father : (Frame.ofMountain result).Node), Frame.Real current →
      (Frame.ofMountain result).rawParent current = some father →
        (Frame.ofMountain result).P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hQRight := hBlockerRight.trans_le (packet.source_path.column_le hNormal.toOrdered)
  have hQBefore := (Frame.Q_column_lt hNormal.toOrdered packet.source_candidate).trans hBefore
  obtain ⟨candidateCopy⟩ := s.prior_effective_occurrence history hLast hQRight hQBefore
  obtain ⟨zCopy, hZRefLocal, _⟩ :
      ∃ zCopy : EffectiveCopyOccurrence p block start references packet.blocker ambient,
        Frame.ref packet.pair.z = zCopy.outputRef ∧
        (Frame.ofMountain ambient).cell packet.pair.z = zCopy.read.outputCell := by
    rcases packet.pair.z_origin with ⟨hUnchanged, _⟩ | ⟨_, zCopy, hRef, hCell⟩
    · exact (not_lt_of_ge hUnchanged hBlockerRight).elim
    · exact ⟨zCopy, hRef, hCell⟩
  have hZRef : Frame.ref comparison.pair.z = (zCopy.extend preserved).outputRef := by
    change Frame.ref (preserved.mapNode packet.pair.z) = zCopy.outputRef
    rw [preserved.mapNode_ref]
    exact hZRefLocal
  have copiedPath := (s.recorded_effective_path history hLast packet.source_path
    hBlockerRight hQBefore candidateCopy zCopy).preserve preserved
  have hSourceUnmarked : source.2.val ∉ (p.marked[source.1.val]?.getD []).map Ref.index := by
    intro hm
    obtain ⟨marker, hMarker, hi⟩ := List.mem_map.mp hm
    have hRef : marker = Frame.ref source := congrArg₂ Ref.mk (p.marker_iff.mp hMarker).1 hi
    exact p.fixed_parent_not_marked packet.source_parent hFixed (hRef ▸ hMarker)
  have hCandidateUnmarked := packet.candidate_unmarked_of_copied_fixed_blocker hFixed hBlockerRight
  have hDistinct : packet.candidate ≠ parent := by
    intro he
    have hLess : parent.1.val < packet.candidate.1.val := hFixed.trans hQRight
    exact (ne_of_lt hLess) (congrArg (fun node => node.1.val) he).symm
  obtain ⟨actual, candidate, hActualRef, hCandidateRef, hQ, _⟩ :=
    comparison.pair.uCopy.candidate_eq_nondirect_of_unmarked_pair hLast hValid hSourceUnmarked
      (candidateCopy.extend preserved) packet.source_parent packet.source_candidate
      hCandidateUnmarked hDistinct
  have hActual : actual = comparison.pair.u := Executable.ref_injective _
    (hActualRef.trans comparison.pair.u_ref.symm)
  subst actual
  have path := copiedPath.toParentPath_of_recognition hValid.toOrdered
    (fun current father _ hReal h => hRaw current father hReal h) hCandidateRef hZRef
    (Frame.Q_real hValid.toOrdered comparison.pair.u_real hQ)
    (Frame.Q_column_lt hValid.toOrdered hQ)
  have hPu := hRaw _ _ comparison.pair.u_real comparison.pair.u_parent
  have hPz := hRaw _ _ comparison.pair.z_real comparison.pair.z_parent
  obtain ⟨hCmpEq, hCmpLt⟩ := s.preserved_blocker_comparison history hLast hStartRun packet hBefore
    preserved hLegal hRun
    (fun current father _ hReal h => hRaw current father hReal h)
    (fun current father _ _ hReal h => hRaw current father hReal h)
  have hle : (Frame.ofMountain result).value comparison.pair.u ≤
      (Frame.ofMountain result).value comparison.pair.z := by
    rcases eq_or_lt_of_le packet.source_value with h | h
    · exact le_of_eq (hCmpEq.mpr h)
    · exact le_of_lt (hCmpLt.mpr h)
  obtain ⟨hE, hN⟩ := eqAt_of_pair hValid.toOrdered comparison.pair.u_real hPu hPz hQ path hle
  exact ⟨fun h => hE (hCmpEq.mpr h), fun h => hN (fun h' => h (hCmpEq.mp h'))⟩

/-- **(TIE) for a fixed father**: either the copy has the equality behaviour of its source with
the copied last record, or the source's last record lies in or left of the root column. -/
theorem fixed_nondirect_eq_cases (execution : ExecutedNodeCopy origin) (hLast : 1 < last)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hNondirect : (Frame.ofMountain p.reduced).Q execution.source ≠ some parent)
    (hFixed : parent.1.val < p.root.column)
    (hRef : Frame.ref node = execution.copy.outputRef) :
    (∃ (blocker : (Frame.ofMountain p.reduced).Node) (z : (Frame.ofMountain result).Node),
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
          cellAt result r = .ok rc → rc.value ≠ (Frame.ofMountain result).value node)) ∨
      ∃ packet : AnySourceBlockerPacket p origin.block origin.start origin.references
          execution.source parent (origin.before.push origin.column),
        packet.blocker.1.val ≤ p.root.column := by
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  rcases origin.after_state.recorded_any_last_blocker origin.after_history hLast origin.start_run
      hParent execution.copy.state.next_lower hBefore with hDirect | hPacket
  · exact (hNondirect hDirect).elim
  obtain ⟨packet⟩ := hPacket
  by_cases hRight : p.root.column < packet.blocker.1.val
  · left
    have hCurrent : (packet.extend origin.preserved).pair.u = node := Executable.ref_injective _
      ((packet.extend origin.preserved).pair.u_ref.trans
        (((packet.extend origin.preserved).pair.uCopy.unique execution.copy).1.trans hRef.symm))
    obtain ⟨hE, hN⟩ := fixed_copied_eq_state origin.after_state origin.after_history hLast
      origin.start_run packet hBefore origin.preserved hRun hFixed hRight
    rw [hCurrent] at hE hN
    exact ⟨packet.blocker, (packet.extend origin.preserved).pair.z,
      ⟨_, packet.source_candidate, packet.source_path⟩, packet.source_last_parent,
      packet.source_value, hE, hN⟩
  · exact Or.inr ⟨packet, le_of_not_gt hRight⟩

/-- **(TIE) for a fixed father whose source chain jumps from the copied part into the good
part**, in the recorded state. The last record is the source blocker itself. -/
theorem fixed_exit_eq_state {block next previousCopies : Nat} {start ambient : Mountain}
    {references : List Ref}
    (s : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) (hLast : 1 < last)
    (hStartRun : (forIn (List.range previousCopies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    {source parent : (Frame.ofMountain p.reduced).Node}
    (packet : AnySourceBlockerPacket p block start references source parent ambient)
    (hBefore : source.1.val < next) (preserved : PreservesColumns ambient result)
    {copies : Nat} (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hFixed : parent.1.val < p.root.column)
    {lastBad exited : (Frame.ofMountain p.reduced).Node}
    (prePath : Frame.ParentPath (Frame.ofMountain p.reduced) packet.candidate lastBad)
    (hExit : (Frame.ofMountain p.reduced).P lastBad = some exited)
    (hRight : p.root.column < lastBad.1.val) (hGood : exited.1.val < p.root.column)
    (tail : Frame.ParentPath (Frame.ofMountain p.reduced) exited packet.blocker) :
    ((Frame.ofMountain p.reduced).value source = (Frame.ofMountain p.reduced).value packet.blocker →
      findParentAux result
        ((Frame.ofMountain result).value (packet.extend preserved).pair.u + 1)
        (packet.extend preserved).pair.u.1.val (Frame.ref (packet.extend preserved).pair.u) =
        .ok (Frame.ref (packet.extend preserved).pair.z)) ∧
    ((Frame.ofMountain p.reduced).value source ≠ (Frame.ofMountain p.reduced).value packet.blocker →
      ∀ (r : Ref) (rc : Cell),
        findParentAux result
          ((Frame.ofMountain result).value (packet.extend preserved).pair.u + 1)
          (packet.extend preserved).pair.u.1.val (Frame.ref (packet.extend preserved).pair.u) =
          .ok r →
        cellAt result r = .ok rc →
        rc.value ≠ (Frame.ofMountain result).value (packet.extend preserved).pair.u) := by
  let comparison := packet.extend preserved
  have hLegal := build_success_legal p.initial_build
  have hNormal := build_normal_of_success p.reduced_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRaw : ∀ (current father : (Frame.ofMountain result).Node), Frame.Real current →
      (Frame.ofMountain result).rawParent current = some father →
        (Frame.ofMountain result).P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hQRight := hRight.trans_le (prePath.column_le hNormal.toOrdered)
  have hQBefore := (Frame.Q_column_lt hNormal.toOrdered packet.source_candidate).trans hBefore
  obtain ⟨candidateCopy⟩ := s.prior_effective_occurrence history hLast hQRight hQBefore
  have hSourceUnmarked : source.2.val ∉ (p.marked[source.1.val]?.getD []).map Ref.index := by
    intro hm
    obtain ⟨marker, hMarker, hi⟩ := List.mem_map.mp hm
    have hRef : marker = Frame.ref source := congrArg₂ Ref.mk (p.marker_iff.mp hMarker).1 hi
    exact p.fixed_parent_not_marked packet.source_parent hFixed (hRef ▸ hMarker)
  have hCandidateUnmarked := p.unmarked_before_fixed_exit prePath hExit hRight hGood
  have hDistinct : packet.candidate ≠ parent := by
    intro he
    exact (ne_of_lt (hFixed.trans hQRight)) (congrArg (fun node => node.1.val) he).symm
  obtain ⟨actual, candidate, hActualRef, hCandidateRef, hQ, _⟩ :=
    comparison.pair.uCopy.candidate_eq_nondirect_of_unmarked_pair hLast hValid hSourceUnmarked
      (candidateCopy.extend preserved) packet.source_parent packet.source_candidate
      hCandidateUnmarked hDistinct
  have hActual : actual = comparison.pair.u := Executable.ref_injective _
    (hActualRef.trans comparison.pair.u_ref.symm)
  subst actual
  have sourcePreserved := s.base_ambient.trans preserved
  have hCopiedPath := (s.recorded_effective_path_to_fixed history hLast prePath hExit
    hRight hQBefore hGood candidateCopy).1.preserve preserved
  have hFirstPath := hCopiedPath.toParentPath_of_recognition hValid.toOrdered
    (fun current father _ hReal h => hRaw current father hReal h) hCandidateRef
    (sourcePreserved.mapNode_ref exited) (Frame.Q_real hValid.toOrdered comparison.pair.u_real hQ)
    (Frame.Q_column_lt hValid.toOrdered hQ)
  have hTail := sourcePreserved.mapNode_parentPath hNormal.toOrdered hValid.toOrdered tail
  have hBlockerGood := (tail.column_le hNormal.toOrdered).trans_lt hGood
  have hZRef : Frame.ref comparison.pair.z = Frame.ref packet.blocker := by
    rcases comparison.pair.z_origin with ⟨_, hRef, _⟩ | ⟨hMoved, _⟩
    · exact hRef
    · exact ((not_lt_of_ge hBlockerGood.le) hMoved).elim
  have hZNode : sourcePreserved.mapNode packet.blocker = comparison.pair.z :=
    Executable.ref_injective _ ((sourcePreserved.mapNode_ref packet.blocker).trans hZRef.symm)
  have path := hFirstPath.trans hTail
  rw [hZNode] at path
  have hPu := hRaw _ _ comparison.pair.u_real comparison.pair.u_parent
  have hPz := hRaw _ _ comparison.pair.z_real comparison.pair.z_parent
  obtain ⟨hCmpEq, hCmpLt⟩ := s.preserved_blocker_comparison history hLast hStartRun packet hBefore
    preserved hLegal hRun
    (fun current father _ hReal h => hRaw current father hReal h)
    (fun current father _ _ hReal h => hRaw current father hReal h)
  have hle : (Frame.ofMountain result).value comparison.pair.u ≤
      (Frame.ofMountain result).value comparison.pair.z := by
    rcases eq_or_lt_of_le packet.source_value with h | h
    · exact le_of_eq (hCmpEq.mpr h)
    · exact le_of_lt (hCmpLt.mpr h)
  obtain ⟨hE, hN⟩ := eqAt_of_pair hValid.toOrdered comparison.pair.u_real hPu hPz hQ path hle
  exact ⟨fun h => hE (hCmpEq.mpr h), fun h => hN (fun h' => h (hCmpEq.mp h'))⟩

end WyPto.Tie

#print axioms WyPto.Tie.eqAt_of_pair
#print axioms WyPto.Tie.nonmarker_right_eq
#print axioms WyPto.Tie.nonmarker_direct_noeq
#print axioms WyPto.Tie.fixed_copied_eq_state
#print axioms WyPto.Tie.fixed_nondirect_eq_cases
#print axioms WyPto.Tie.fixed_exit_eq_state
