import WyPto.Tie.FillNoEq
import WyPto.Tie.CopiedStrict
import WyPto.Total.EqAtFrame
import OmegaY.Expansion.FinalPhysicalMarkerRecognition

/-!
# Preservation of equality searches at physical copies of markers

For a real marker `μ` of the source with no equality, its physical copy `φ(μ)` has none either
(paper 13-tie (T2)). If the source search ends at once (`Q(μ) = P(μ)`), so does the copy's.
Otherwise the copy's search follows the copies of the source records and ends at the copy of
the last record `z`; Phyrion's `compare_effective_all` turns `v(φ(μ)) < v(φ(z))` into the same
comparison of the effective copies `ψ(μ)`, `ψ(z)`, which is (C) (`CopiedStrict.lean`).
The two step lemmas are copies of Phyrion's `recognize_direct_all`
(`ActualLowPhysicalCases.lean`) and `physical_comparison_criterion_all`
(`PhysicalRootNondirect.lean`) with the last record and its column tracked for both strict and equal values.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

/-- The search at threshold v+1 finds the value v in column k. -/
def Lands (A : Mountain) (u : (Frame.ofMountain A).Node) (k : Nat) : Prop :=
  ∃ r c, findParentAux A ((Frame.ofMountain A).value u + 1) u.1.val (Frame.ref u) = .ok r ∧
    cellAt A r = .ok c ∧ c.value = (Frame.ofMountain A).value u ∧ r.column = k

theorem PreservesColumns.lands {A R : Mountain} (h : PreservesColumns A R)
    {u : (Frame.ofMountain A).Node} {k : Nat} (hl : Lands A u k) :
    Lands R (h.mapNode u) k := by
  obtain ⟨r, c, hf, hc, hv, hr⟩ := hl
  have hu : (Frame.ref u).column < A.size := u.1.isLt
  obtain ⟨nodes, hn, _⟩ := cellAt_ok_iff.mp hc
  have hval : (Frame.ofMountain R).value (h.mapNode u) = (Frame.ofMountain A).value u :=
    congrArg Cell.value (h.mapNode_cell u)
  refine ⟨r, c, ?_, (h.cellAt (Array.getElem?_eq_some_iff.mp hn).1).trans hc, hv.trans hval.symm, hr⟩
  rw [hval, h.mapNode_ref, h.mapNode_column]
  exact (findParentAux_eq_of_left_columns (cellAt_eq_of_column_eq (h _ hu))
    (fun i hi => h i (hi.trans hu)) _ _).trans hf

/-- No equality is kept by complete column preservation. -/
theorem PreservesColumns.noEqAt {A R : Mountain} (h : PreservesColumns A R)
    (hA : (Frame.ofMountain A).Ordered) {u : (Frame.ofMountain A).Node} (hNo : NoEqAt A u) :
    NoEqAt R (h.mapNode u) := by
  intro r rc hf hrc hv
  have hval : (Frame.ofMountain R).value (h.mapNode u) = (Frame.ofMountain A).value u :=
    congrArg Cell.value (h.mapNode_cell u)
  rw [hval, h.mapNode_ref u, h.mapNode_column u] at hf
  rw [hval] at hv
  have huA : (Frame.ref u).column < A.size := u.1.isLt
  have hEq : findParentAux A ((Frame.ofMountain A).value u + 1) u.1.val (Frame.ref u) =
      findParentAux R ((Frame.ofMountain A).value u + 1) u.1.val (Frame.ref u) :=
    findParentAux_eq_of_left_columns (cellAt_eq_of_column_eq (h _ huA).symm)
      (fun c hc => (h c (hc.trans huA)).symm) _ _
  rw [← hEq] at hf
  have ht := Executable.findParentAux_toOption hA ((Frame.ofMountain A).value u + 1) u.1.val u
  rw [hf] at ht
  cases hs : ((Frame.ofMountain A).Q u).bind
      ((Frame.ofMountain A).seek ((Frame.ofMountain A).value u + 1) u.1.val) with
  | none => rw [hs] at ht; simp [Except.toOption] at ht
  | some y =>
    rw [hs] at ht
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at ht
    have hy : Canonical.cellAt A r = Canonical.cellAt R r := by
      rw [ht]
      exact cellAt_eq_of_column_eq (h _ y.1.isLt).symm
    exact hNo r rc hf (hy.trans hrc) hv

namespace PhysicalMarkerRead

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start result : Mountain} {references : List Ref}
  {source : (Frame.ofMountain p.reduced).Node}
  {copy : EffectiveCopyOccurrence p block start references source result}
  (physical : PhysicalMarkerRead copy)

/-- **A direct source search stays direct at the physical copy**, so the copy has no
equality. -/
theorem direct_noEq (hLast : 1 < last) {copies : Nat}
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (hMarked : BucketMem p.marked source.1.val (Frame.ref source))
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P source = some parent)
    (hDirect : (Frame.ofMountain p.reduced).Q source = some parent)
    {node : (Frame.ofMountain result).Node} (hRef : Frame.ref node = physical.outputRef) :
    NoEqAt result node := by
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hNormal := build_normal_of_success p.reduced_build
  have hReal := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered hParent).1.trans (Frame.P_value hNormal.toOrdered hParent).2)
  obtain ⟨actual, hActual, hBound, _⟩ := p.real_marker_parent hReal hMarked
  have he : actual = parent := Option.some.inj (hActual.symm.trans hParent)
  subst actual
  obtain ⟨current, candidate, hCurrentRef, _, hQ, _, hCandidateColumn, _⟩ :=
    physical.candidate_frontier hValid hMarked hReal hDirect hBound
  have hCurrent : current = node := Executable.ref_injective _ (hCurrentRef.trans hRef.symm)
  subst current
  obtain ⟨reference, hEdge, hColumn⟩ := physical.raw_parent_column_all hLast hMarked hParent
  have hEdgeCopy := hEdge
  obtain ⟨_, _, parentCell, _, _, _, hRead⟩ := hEdgeCopy
  obtain ⟨father, hFatherRef, _⟩ := Canonical.frame_node_of_cellAt hRead
  have hRaw := hEdge.rawParent hRef hFatherRef
  have hNodeReal := physical.frame_real hReal hRef
  have hSame := Frame.Q_eq_rawParent_of_column hValid.toOrdered
    (OmegaY.Expansion.expandDiagram_raw_geometry hLegal hRun).rawRowGeometry
    (OmegaY.Expansion.expandDiagram_raw_father_upper_bound hLegal hRun)
    hNodeReal hQ hRaw (Fin.ext (hCandidateColumn.trans
      ((congrArg Ref.column hFatherRef).trans hColumn).symm))
  subst candidate
  have hP := (OmegaY.Expansion.expandDiagram_equations hLegal hRun).1.P_of_Q_rawParent
    hValid hNodeReal hQ hRaw
  exact noEqAt_of_Q_eq_P hValid.toOrdered hQ hP

end PhysicalMarkerRead

namespace AnySourceBlockerPacket

variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {block : Nat} {start ambient : Mountain} {references : List Ref}
  {source parent : (Frame.ofMountain p.reduced).Node}
  (packet : AnySourceBlockerPacket p block start references source parent ambient)

/-- **The last record of a physical copy, for both comparison outcomes.** -/
theorem physical_record_all
    {next copies : Nat} (s : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) (hLast : 1 < last)
    (hStartRun : (forIn (List.range copies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    (physical : PhysicalMarkerRead packet.pair.uCopy)
    (hMarked : BucketMem p.marked source.1.val (Frame.ref source))
    (hBefore : source.1.val < next)
    (hLeft : ∀ (node father : (Frame.ofMountain ambient).Node),
      node.1.val < physical.outputRef.column → Real node →
      (Frame.ofMountain ambient).rawParent node = some father →
        (Frame.ofMountain ambient).P node = some father) :
    ∃ u : (Frame.ofMountain ambient).Node, Frame.ref u = physical.outputRef ∧
      ((Frame.ofMountain ambient).value packet.pair.u < (Frame.ofMountain ambient).value packet.pair.z →
        NoEqAt ambient u) ∧
      ((Frame.ofMountain ambient).value packet.pair.u = (Frame.ofMountain ambient).value packet.pair.z →
        Lands ambient u (packet.blocker.1.val + block * (p.reduced.size - 1 - p.root.column))) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain ambient
  have hNormal := build_normal_of_success p.reduced_build
  have hReal := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered packet.source_parent).1.trans
      (Frame.P_value hNormal.toOrdered packet.source_parent).2)
  obtain ⟨actualParent, hActualParent, hParentBound, hSourceRow⟩ := p.real_marker_parent hReal hMarked
  have he : actualParent = parent := Option.some.inj (hActualParent.symm.trans packet.source_parent)
  subst actualParent
  have hZRight : p.root.column < packet.blocker.1.val :=
    hParentBound.trans_lt (Frame.P_column_lt hNormal.toOrdered packet.source_last_parent)
  have hQRight : p.root.column < packet.candidate.1.val :=
    hZRight.trans_le (packet.source_path.column_le hNormal.toOrdered)
  have hQBefore := (Frame.Q_column_lt hNormal.toOrdered packet.source_candidate).trans hBefore
  have hQMarked := (p.marked_candidate_of_right packet.source_parent packet.source_candidate hMarked hQRight).1
  obtain ⟨root, hRootRef, _⟩ := Canonical.frame_node_of_cellAt p.restored_root
  have hMarkers : markers p.reduced (Frame.ref root) = .ok p.marked := by
    simpa only [hRootRef] using p.markers_built
  have hZMarked := (build_common_parent_marker_iff p.reduced_build hMarkers packet.source_parent
    packet.source_last_parent packet.source_z_upper packet.source_lower packet.source_overlap
    ((congrArg Ref.column hRootRef).trans_le hParentBound)).mp hMarked
  obtain ⟨candidateCopy⟩ := s.prior_effective_occurrence history hLast hQRight hQBefore
  obtain ⟨candidatePhysical⟩ := candidateCopy.physical_marker_read hQMarked
  obtain ⟨zCopy, hZEffectiveRef, hZEffectiveCell⟩ :
      ∃ zCopy : EffectiveCopyOccurrence p block start references packet.blocker ambient,
        Frame.ref packet.pair.z = zCopy.outputRef ∧ G.cell packet.pair.z = zCopy.read.outputCell := by
    rcases packet.pair.z_origin with ⟨hFixed, _⟩ | ⟨_, zCopy, hRef, hCell⟩
    · exact (not_lt_of_ge hFixed hZRight).elim
    · exact ⟨zCopy, hRef, hCell⟩
  obtain ⟨zPhysical⟩ := zCopy.physical_marker_read hZMarked
  have rawPath := s.recorded_physical_path history hLast packet.source_path hQMarked hZRight hQBefore
    candidatePhysical zPhysical
  obtain ⟨u, candidate, hURef, hCandidateRef, hQ, _⟩ :=
    physical.candidate_eq_of_candidate_right s.ambient_valid hMarked candidatePhysical
      packet.source_parent packet.source_candidate hQRight
  obtain ⟨z, hZRef, hZCell⟩ := Canonical.frame_node_of_cellAt zPhysical.output_read
  have hUCell : G.cell u = physical.cell := Except.ok.inj
    ((Canonical.cellAt_of_frame_node ambient u).symm.trans (by simpa only [hURef] using physical.output_read))
  have hUReal := physical.frame_real hReal hURef
  have hZRealSource := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered packet.source_last_parent).1.trans
      (Frame.P_value hNormal.toOrdered packet.source_last_parent).2)
  have hZReal := zPhysical.frame_real hZRealSource hZRef
  obtain ⟨uParentRef, hUEdge, hUParentColumn⟩ := physical.raw_parent_column_all hLast hMarked packet.source_parent
  obtain ⟨zParentRef, hZEdge, hZParentColumn⟩ := zPhysical.raw_parent_column_all hLast hZMarked packet.source_last_parent
  have hUEdgeRead := hUEdge
  have hZEdgeRead := hZEdge
  obtain ⟨_, _, _, _, _, _, hUParentRead⟩ := hUEdgeRead
  obtain ⟨_, _, _, _, _, _, hZParentRead⟩ := hZEdgeRead
  obtain ⟨uParent, hUParentRef, _⟩ := Canonical.frame_node_of_cellAt hUParentRead
  obtain ⟨zParent, hZParentRef, _⟩ := Canonical.frame_node_of_cellAt hZParentRead
  have hRawU := hUEdge.rawParent hURef hUParentRef
  have hRawZ := hZEdge.rawParent hZRef hZParentRef
  have hZSourceRow := (build_marked_parent_bounds p.reduced_build hMarkers packet.source_last_parent hZMarked).2
  have hRows : G.height u = G.height z := by
    change (G.cell u).row = (G.cell z).row
    rw [hUCell, hZCell, physical.source_row, zPhysical.source_row]
    exact hSourceRow.trans hZSourceRow.symm
  have hParentColumns : uParent.1 = zParent.1 := Fin.ext
    (((congrArg Ref.column hUParentRef).trans hUParentColumn).trans
      ((congrArg Ref.column hZParentRef).trans hZParentColumn).symm)
  obtain ⟨hRawGeometry, hFatherBound⟩ := s.raw_invariants_of_start_run history hLast hStartRun
  have hParents := Frame.rawParent_eq_of_child_height_parent_column s.ambient_valid.toOrdered
    hRawGeometry hFatherBound hUReal hZReal hRawU hRawZ hRows hParentColumns
  have hRawZ' : G.rawParent z = some uParent := by simpa only [hParents] using hRawZ
  have hUColumn : u.1.val = physical.outputRef.column := congrArg Ref.column hURef
  have hLeftAtU : ∀ (node father : G.Node), node.1.val < u.1.val → Real node →
      G.rawParent node = some father → G.P node = some father := by
    intro node father hColumn hNodeReal hRaw
    exact hLeft node father (hColumn.trans_eq hUColumn) hNodeReal hRaw
  have path := rawPath.toParentPath_of_recognition s.ambient_valid.toOrdered hLeftAtU
    hCandidateRef hZRef (Frame.Q_real s.ambient_valid.toOrdered hUReal hQ)
    (Frame.Q_column_lt s.ambient_valid.toOrdered hQ)
  have hZP := hLeftAtU z uParent
    ((path.column_le s.ambient_valid.toOrdered).trans_lt (Frame.Q_column_lt s.ambient_valid.toOrdered hQ))
    hZReal hRawZ'
  have hSums := s.mountainSums_of_start_run history hLast hStartRun
  obtain ⟨upper, hUpper, _⟩ := Frame.rawParent_spec hRawU
  obtain ⟨actual, hActual, _, _, hSmall, _⟩ := hSums.rawParent_upper s.ambient_valid hUReal hUpper
  have he : actual = uParent := Option.some.inj (hActual.symm.trans hRawU)
  subst actual
  have hcmp := physical.compare_effective_all zPhysical hLast s.ambient_valid hSums
    packet.source_parent packet.source_last_parent hMarked hZMarked hParentBound
  have hc : (G.value u ≤ G.value z ↔ G.value packet.pair.u ≤ G.value packet.pair.z) ∧
      (G.value u < G.value z ↔ G.value packet.pair.u < G.value packet.pair.z) := by
    simp only [Frame.value, hUCell, hZEffectiveCell]
    rw [hZCell, packet.pair.u_cell]
    exact hcmp
  refine ⟨u, hURef, ?_, ?_⟩
  · intro hStrict
    have hValues := hc.2.mpr hStrict
    have hP := Frame.P_of_record_barrier s.ambient_valid.toOrdered hQ path hZP hValues.le hSmall
    intro r rc hf hrc
    exact WyPto.Chain.no_eq_of_record s.ambient_valid.toOrdered hUReal hP hQ path hZP hValues hf hrc
  · intro hEq
    have hValues : G.value u = G.value z :=
      le_antisymm (hc.1.mpr hEq.le) (le_of_not_gt fun h => (hc.2.mp h).ne hEq)
    have hP := Frame.P_of_record_barrier s.ambient_valid.toOrdered hQ path hZP hValues.le hSmall
    refine ⟨Frame.ref z, G.cell z,
      WyPto.Chain.search_succ_of_record s.ambient_valid.toOrdered hP hQ path hZP hValues.symm,
      Canonical.cellAt_of_frame_node ambient z, hValues.symm, ?_⟩
    rw [hZRef]
    exact zCopy.data.destination.symm

/-- **The physical copy has no equality when the effective copies keep `<`.** -/
theorem physical_noEq_criterion_all
    {next copies : Nat} (s : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) (hLast : 1 < last)
    (hStartRun : (forIn (List.range copies) p.reduced (fun block mountain => do
      let next ← copyBlock mountain p.marked p.boundaries p.root.column
        (p.initial.size - 1 - p.root.column) (block + 1)
      pure (.yield next)) : Result Mountain) = .ok start)
    (physical : PhysicalMarkerRead packet.pair.uCopy)
    (hMarked : BucketMem p.marked source.1.val (Frame.ref source))
    (hBefore : source.1.val < next)
    (hLeft : ∀ (node father : (Frame.ofMountain ambient).Node),
      node.1.val < physical.outputRef.column → Real node →
      (Frame.ofMountain ambient).rawParent node = some father →
        (Frame.ofMountain ambient).P node = some father) :
    (Frame.ofMountain ambient).value packet.pair.u < (Frame.ofMountain ambient).value packet.pair.z →
      ∃ u : (Frame.ofMountain ambient).Node, Frame.ref u = physical.outputRef ∧ NoEqAt ambient u := by
  intro h
  obtain ⟨u, hu, hn, _⟩ := packet.physical_record_all s history hLast hStartRun physical
    hMarked hBefore hLeft
  exact ⟨u, hu, hn h⟩

end AnySourceBlockerPacket

namespace ExecutedNodeCopy

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}

/-- **(T2): the physical copy of a real marker without equality has no equality.** -/
theorem physical_tie (execution : ExecutedNodeCopy origin) (hLast : 1 < last) {copies : Nat}
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (physical : PhysicalMarkerRead execution.copy)
    (hSourceReal : Real execution.source)
    (hMarked : BucketMem p.marked execution.source.1.val (Frame.ref execution.source))
    (hRef : Frame.ref node = physical.outputRef)
    : (NoEqAt p.reduced execution.source → NoEqAt result node) ∧
      ∀ k, Lands p.reduced execution.source k → p.root.column < k ∧
        Lands result node (k + origin.block * (p.reduced.size - 1 - p.root.column)) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hNormal := build_normal_of_success p.reduced_build
  have hF := hNormal.toOrdered
  obtain ⟨parent, hParent, hParentBound, _⟩ := p.real_marker_parent hSourceReal hMarked
  by_cases hDirect : F.Q execution.source = some parent
  · refine ⟨fun _ => physical.direct_noEq hLast hRun hMarked hParent hDirect hRef, ?_⟩
    rintro k ⟨r, c, hf, hc, hv, _⟩
    exact False.elim (noEqAt_of_Q_eq_P hF hDirect hParent r c hf hc hv)
  have hRaw : ∀ (current father : G.Node), Frame.Real current →
      G.rawParent current = some father → G.P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  rcases origin.after_state.recorded_any_last_blocker origin.after_history hLast origin.start_run
      hParent execution.copy.state.next_lower hBefore with hD | hPacket
  · exact (hDirect hD).elim
  obtain ⟨comparison⟩ := hPacket
  let finalComparison := comparison.extend origin.preserved
  obtain ⟨localPhysical⟩ := comparison.pair.uCopy.physical_marker_read hMarked
  let finalPhysical : PhysicalMarkerRead finalComparison.pair.uCopy := {
    index := localPhysical.index
    cell := localPhysical.cell
    output_at := localPhysical.output_at
    source_row := localPhysical.source_row }
  have hPhysicalRef : localPhysical.outputRef = physical.outputRef :=
    finalPhysical.unique_ref physical hValid
  have hLocalLeft : ∀ (current father : (Frame.ofMountain (origin.before.push origin.column)).Node),
      current.1.val < localPhysical.outputRef.column → Real current →
      (Frame.ofMountain (origin.before.push origin.column)).rawParent current = some father →
        (Frame.ofMountain (origin.before.push origin.column)).P current = some father := by
    intro current father _ hReal hRawLocal
    have hP := hRaw (origin.preserved.mapNode current) (origin.preserved.mapNode father)
      (origin.preserved.mapNode_real hReal) (origin.preserved.mapNode_rawParent hRawLocal)
    have hFind := (Executable.findParent_ref_iff hValid.toOrdered _ _).mpr hP
    rw [origin.preserved.mapNode_ref, origin.preserved.mapNode_ref,
      origin.preserved.findParent current.1.isLt] at hFind
    exact (Executable.findParent_ref_iff origin.after_state.ambient_valid.toOrdered current father).mp hFind
  obtain ⟨uA, huA, hNeg, hPos⟩ := comparison.physical_record_all origin.after_state origin.after_history hLast
    origin.start_run localPhysical hMarked hBefore hLocalLeft
  have hBlockerRight : p.root.column < comparison.blocker.1.val :=
    hParentBound.trans_lt (Frame.P_column_lt hF comparison.source_last_parent)
  obtain ⟨hCmpEq, hCmpLt⟩ := origin.after_state.preserved_copied_blocker_comparison origin.after_history
    hLast origin.start_run comparison hBefore origin.preserved hLegal hRun
    (fun current father _ hReal h => hRaw current father hReal h)
    (fun current father _ _ hReal h => hRaw current father hReal h) hBlockerRight
  have hEqNode : origin.preserved.mapNode uA = node := Executable.ref_injective _ (by
    rw [origin.preserved.mapNode_ref, huA, hPhysicalRef, hRef])
  rw [(comparison.extend_values origin.preserved).1, (comparison.extend_values origin.preserved).2]
    at hCmpEq hCmpLt
  constructor
  · intro hNo
    have hSrcLt : F.value execution.source < F.value comparison.blocker :=
      lt_of_le_of_ne comparison.source_value (fun h => ne_of_noEqAt hF hNo hParent
        comparison.source_candidate comparison.source_path comparison.source_last_parent h.symm)
    rw [← hEqNode]
    exact origin.preserved.noEqAt origin.after_state.ambient_valid.toOrdered (hNeg (hCmpLt.mpr hSrcLt))
  · rintro k ⟨r, c, hf, hc, hv, rfl⟩
    obtain ⟨q, z, hQ, hp, hz, hval, hPz⟩ :=
      WyPto.Chain.eqAt_frame_path hF _ _ hParent hf hc hv
    have heq : q = comparison.candidate := Option.some.inj (hQ.symm.trans comparison.source_candidate)
    subst q
    have he := WyPto.Chain.chain_same_parent hF hp comparison.source_path hPz comparison.source_last_parent
    subst z
    rw [← hz]
    have ht := origin.preserved.lands (hPos (hCmpEq.mpr hval.symm))
    rw [hEqNode] at ht
    exact ⟨hBlockerRight, ht⟩

theorem physical_noeq (execution : ExecutedNodeCopy origin) (hLast : 1 < last) {copies : Nat}
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (physical : PhysicalMarkerRead execution.copy)
    (hSourceReal : Real execution.source)
    (hMarked : BucketMem p.marked execution.source.1.val (Frame.ref execution.source))
    (hRef : Frame.ref node = physical.outputRef)
    (hNo : NoEqAt p.reduced execution.source) :
    NoEqAt result node := by
  exact (execution.physical_tie hLast hRun physical hSourceReal hMarked hRef).1 hNo

end ExecutedNodeCopy

end OmegaY.Expansion

#print axioms OmegaY.Expansion.PreservesColumns.noEqAt
#print axioms OmegaY.Expansion.PhysicalMarkerRead.direct_noEq
#print axioms OmegaY.Expansion.AnySourceBlockerPacket.physical_noEq_criterion_all
#print axioms OmegaY.Expansion.ExecutedNodeCopy.physical_noeq

#print axioms OmegaY.Expansion.ExecutedNodeCopy.physical_tie
