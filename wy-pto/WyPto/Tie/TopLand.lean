import WyPto.Tie.RootRecordEq
import OmegaY.Expansion.ActualNextHighestBoundary

/-!
# The copy of the top node lands at its source

Step 2 of the assembly of `HypTieD1` (notes/42-tie-lean.md). In the first copied block, let the source
`m` lie in the last column `x₀` of the reduced mountain, with its father left of the root column and
its last record a root-column node. If the node above `m` lies higher than the copy `ψ(m)`, then
the equality search of `ψ(m)` lands at `m` itself.
-/

namespace OmegaY.Expansion

open Canonical Geometry Frame

namespace ExecutedNodeCopy

variable {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
  {node : (Frame.ofMountain result).Node} {origin : CopiedNodeOrigin p result node}
  (execution : ExecutedNodeCopy origin)

theorem root_record_lands (hLast : 1 < last) {copies : Nat}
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
    (hRef : Frame.ref node = execution.copy.outputRef)
    (hBlock : origin.block = 1)
    (hSourceColumn : execution.source.1.val = p.reduced.size - 1)
    (hUpper : ∀ upper, (Frame.ofMountain p.reduced).upper execution.source = some upper →
      (Frame.ofMountain result).height node < (Frame.ofMountain p.reduced).height upper) :
    (Frame.ofMountain result).value node = (Frame.ofMountain p.reduced).value execution.source ∧
    findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val (Frame.ref node) =
      .ok (Frame.ref execution.source) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  obtain ⟨boundary, z', hCut, hBC, hBF, hBz, hPz, ⟨par', hPn, hpar'⟩, hValue, _, hE, _⟩ :=
    execution.root_record_eq hLast hCopies hRun hParent hFixed hCandidate hCandidateRight
      hRootColumn hPath hRootP hLow hRef
  have hPres : PreservesColumns origin.start result := origin.state.start_preserved.trans
    ((PreservesColumns.push origin.before origin.column).trans origin.preserved)
  have base : PreservesColumns p.reduced origin.start := origin.state.base_preserved
  let w := base.mapNode execution.source
  have hStartSize : origin.start.size = p.reduced.size := by
    have h1 := origin.state.start_size
    have h2 := origin.source_right
    have h3 := origin.source_bound
    rw [hBlock] at h1
    omega
  have hwColumn : w.1.val = origin.start.size - 1 := by
    rw [base.mapNode_column, hSourceColumn, hStartSize]
  -- the boundary node is the image of the source
  have hRead := Canonical.cellAt_of_frame_node result node
  rw [hRef, execution.copy.output_read] at hRead
  have hRow : G.height node = execution.copy.read.outputCell.row :=
    congrArg Cell.row (Except.ok.inj hRead).symm
  have hBelow : (Frame.ofMountain origin.start).height w ≤ G.height node := by
    rw [base.mapNode_height, hRow]
    exact execution.copy.read.source_row_le_output
  have hBarrier : ∀ upper, (Frame.ofMountain origin.start).upper w = some upper →
      G.height node < (Frame.ofMountain origin.start).height upper := by
    intro upper hU
    rw [base.mapNode_upper_eq] at hU
    cases hF : F.upper execution.source with
    | none => rw [hF] at hU; simp at hU
    | some up =>
      rw [hF] at hU
      simp only [Option.map_some, Option.some.injEq] at hU
      rw [← hU, base.mapNode_height]
      exact hUpper up hF
  have hFront := frontierAt_eq_of_upper_barrier origin.state.start_valid.toOrdered hCut hBelow
    hBarrier
  have hwEq : boundary = w := by
    have hcol : boundary.1 = w.1 := Fin.ext (hBC.trans hwColumn.symm)
    rw [← hBF, hcol, hFront]
  subst hwEq
  -- the last record is the image of the source
  have total : PreservesColumns p.reduced result := base.trans hPres
  have hmm : hPres.mapNode w = total.mapNode execution.source :=
    Executable.ref_injective G ((hPres.mapNode_ref _).trans ((base.mapNode_ref _).trans
      (total.mapNode_ref _).symm))
  have hPw : G.P (hPres.mapNode w) = some par' := by
    rw [hmm, total.mapNode_P hNormal.toOrdered hValid.toOrdered hParent]
    congr 1
    exact Executable.ref_injective G ((total.mapNode_ref parent).trans hpar'.symm)
  have hz : hPres.mapNode w = z' :=
    WyPto.Chain.chain_same_parent hValid.toOrdered (.refl _) hBz hPw (hPz.trans hPn)
  have hzValue : G.value z' = F.value execution.source := by
    rw [← hz, hmm]
    exact congrArg Cell.value (total.mapNode_cell execution.source)
  have hzRef : Frame.ref z' = Frame.ref execution.source := by
    rw [← hz, hmm]
    exact total.mapNode_ref execution.source
  refine ⟨hValue, ?_⟩
  rw [← hzRef]
  exact hE (hValue.trans hzValue.symm)

/-- Step 2 when the source's first candidate is the root itself (this happens when
`c_r = x₀ - 1`): the copy's first candidate is the image of the source, so the copy's equality
search stops there at once. -/
theorem highest_root_lands (hLast : 1 < last) {copies : Nat}
    (hCopies : 0 < copies) (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent candidate : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    (hFixed : parent.1.val < p.root.column)
    (hCandidate : (Frame.ofMountain p.reduced).Q execution.source = some candidate)
    (hRoot : Frame.ref candidate = p.root)
    (hRef : Frame.ref node = execution.copy.outputRef)
    (hBlock : origin.block = 1)
    (hSourceColumn : execution.source.1.val = p.reduced.size - 1)
    (hUpper : ∀ upper, (Frame.ofMountain p.reduced).upper execution.source = some upper →
      (Frame.ofMountain result).height node < (Frame.ofMountain p.reduced).height upper) :
    (Frame.ofMountain result).value node = (Frame.ofMountain p.reduced).value execution.source ∧
    findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val (Frame.ref node) =
      .ok (Frame.ref execution.source) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  let copy := execution.copy
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRaw : ∀ (current father : G.Node), Frame.Real current →
      G.rawParent current = some father → G.P current = some father := by
    intro current father hReal h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
    exact h
  have hRootColumn : candidate.1.val = p.root.column := congrArg Ref.column hRoot
  -- the father of the copy is the image of the source's father, and the value is kept
  have hBefore : execution.source.1.val < origin.sourceColumn + 1 := by
    rw [execution.source_column]
    omega
  rcases origin.after_state.recorded_any_last_blocker origin.after_history hLast origin.start_run
      hParent execution.copy.state.next_lower hBefore with hDirect | hPacket
  · have he := Option.some.inj (hCandidate.symm.trans hDirect)
    have hc : candidate.1.val = parent.1.val := congrArg (fun v => v.1.val) he
    omega
  obtain ⟨packet⟩ := hPacket
  let comparison := packet.extend origin.preserved
  have hCurrent : comparison.pair.u = node := Executable.ref_injective _
    (comparison.pair.u_ref.trans ((comparison.pair.uCopy.unique execution.copy).1.trans hRef.symm))
  have hPu := hRaw _ _ comparison.pair.u_real comparison.pair.u_parent
  have hParentRef : Frame.ref comparison.pair.parent = Frame.ref parent := by
    rcases comparison.pair.parent_origin with ⟨_, hRef, _⟩ | ⟨hRootP, _⟩ | ⟨hRight, _⟩
    · exact hRef
    · exact False.elim (ne_of_lt hFixed hRootP)
    · exact False.elim (not_lt_of_ge hFixed.le hRight)
  have hValue : G.value comparison.pair.u = F.value execution.source :=
    (congrArg Cell.value comparison.pair.u_cell).trans
      (comparison.pair.uCopy.value_of_fixed_parent_expansion hLast hLegal hRun
        packet.source_parent hFixed)
  rw [hCurrent] at hPu hValue
  -- the copy's first candidate is the boundary frontier (Phyrion's
  -- `candidate_highest_root_records`)
  have hReal := Frame.real_of_value_pos hNormal.toOrdered
    ((Frame.P_value hNormal.toOrdered hParent).1.trans (Frame.P_value hNormal.toOrdered hParent).2)
  have hUnmarked : execution.source.2.val ∉
      (p.marked[execution.source.1.val]?.getD []).map Ref.index := by
    intro h
    obtain ⟨marker, hm, hi⟩ := List.mem_map.mp h
    have he : marker = Frame.ref execution.source := congrArg₂ Ref.mk (p.marker_iff.mp hm).1 hi
    exact p.fixed_parent_not_marked hParent hFixed (he ▸ hm)
  have hNoPremature :=
    (copy.state.column_data_parent_inputs hLast execution.source.1.isLt copy.data).1
  obtain ⟨copied, hCopy, hShape⟩ := copy.read.nonmarker_copy_execution hNoPremature hUnmarked
  obtain ⟨actualSource, actualCandidate, hSourceRef, _, hQ, _, hColumn, hCut, hFront⟩ :=
    copy.candidate_frontier_all_columns hValid hReal hCopy hShape hCandidate
  have hPreserved : PreservesColumns origin.start result := copy.state.start_preserved.trans
    ((PreservesColumns.push copy.before copy.column).trans copy.preserved)
  have hWidth : 0 < origin.start.size := by have := copy.state.start_size; omega
  let boundary : (Frame.ofMountain origin.start).Node :=
    frontierAt copy.state.start_valid.toOrdered copy.read.outputCell.row hCut
      ⟨origin.start.size - 1, by change origin.start.size - 1 < origin.start.size; omega⟩
  have hBoundaryFront : frontierAt copy.state.start_valid.toOrdered copy.read.outputCell.row hCut
      boundary.1 = boundary := by
    rw [(frontierAt_spec copy.state.start_valid.toOrdered hCut _).1]
  have hBoundaryColumn : boundary.1.val = origin.start.size - 1 :=
    congrArg Fin.val (frontierAt_spec copy.state.start_valid.toOrdered hCut _).1
  have hExpected := frontierAt_of_same_column copy.state.start_valid.toOrdered hValid.toOrdered
    hCut hBoundaryFront (hPreserved.mapNode_ref boundary) (hPreserved _ boundary.1.isLt)
  have hActualColumn : actualCandidate.1.val = p.root.column +
      origin.block * (p.reduced.size - 1 - p.root.column) := by
    simpa only [hRootColumn, lt_self_iff_false, if_false] using hColumn
  have hc : (hPreserved.mapNode boundary).1 = actualCandidate.1 := by
    apply Fin.ext
    rw [hPreserved.mapNode_column, hBoundaryColumn, hActualColumn]
    have hSize := copy.state.start_size
    omega
  have he : hPreserved.mapNode boundary = actualCandidate := by
    rw [hc, hFront] at hExpected
    exact hExpected.symm
  have hActual : actualSource = node := Executable.ref_injective G (hSourceRef.trans hRef.symm)
  subst hActual
  -- the boundary frontier is the image of the source
  have base : PreservesColumns p.reduced origin.start := origin.state.base_preserved
  let w := base.mapNode execution.source
  have hStartSize : origin.start.size = p.reduced.size := by
    have h1 := origin.state.start_size
    have h2 := origin.source_right
    have h3 := origin.source_bound
    rw [hBlock] at h1
    omega
  have hRead := Canonical.cellAt_of_frame_node result actualSource
  rw [hRef, execution.copy.output_read] at hRead
  have hRow : G.height actualSource = execution.copy.read.outputCell.row :=
    congrArg Cell.row (Except.ok.inj hRead).symm
  have hBelow : (Frame.ofMountain origin.start).height w ≤ copy.read.outputCell.row := by
    rw [base.mapNode_height]
    exact execution.copy.read.source_row_le_output
  have hBarrier : ∀ upper, (Frame.ofMountain origin.start).upper w = some upper →
      copy.read.outputCell.row < (Frame.ofMountain origin.start).height upper := by
    intro upper hU
    rw [base.mapNode_upper_eq] at hU
    cases hF : F.upper execution.source with
    | none => rw [hF] at hU; simp at hU
    | some up =>
      rw [hF] at hU
      simp only [Option.map_some, Option.some.injEq] at hU
      rw [← hU, base.mapNode_height]
      have := hUpper up hF
      rw [hRow] at this
      exact this
  have hFrontW := frontierAt_eq_of_upper_barrier copy.state.start_valid.toOrdered hCut hBelow
    hBarrier
  have hwEq : boundary = w := by
    have hcol : (⟨origin.start.size - 1, by change origin.start.size - 1 < origin.start.size; omega⟩ :
        Fin (Frame.ofMountain origin.start).width) = w.1 := by
      apply Fin.ext
      change origin.start.size - 1 = w.1.val
      rw [base.mapNode_column, hSourceColumn, hStartSize]
    change frontierAt copy.state.start_valid.toOrdered copy.read.outputCell.row hCut _ = w
    rw [hcol, hFrontW]
  have total : PreservesColumns p.reduced result := base.trans hPreserved
  have hmm : actualCandidate = total.mapNode execution.source := by
    rw [← he, hwEq]
    exact Executable.ref_injective G ((hPreserved.mapNode_ref _).trans ((base.mapNode_ref _).trans
      (total.mapNode_ref _).symm))
  rw [hmm] at hQ
  have hPq : G.P (total.mapNode execution.source) = some comparison.pair.parent := by
    rw [total.mapNode_P hNormal.toOrdered hValid.toOrdered hParent]
    congr 1
    exact Executable.ref_injective G ((total.mapNode_ref parent).trans hParentRef.symm)
  have hvq : G.value (total.mapNode execution.source) = G.value actualSource := by
    rw [hValue]
    exact congrArg Cell.value (total.mapNode_cell execution.source)
  refine ⟨hValue, ?_⟩
  rw [← total.mapNode_ref execution.source]
  exact WyPto.Chain.search_succ_of_record hValid.toOrdered hPu hQ (.refl _) hPq hvq

/-- **Step 2 from the source pattern.** In the first copied block, let the source `m` lie in the
last column, below `τ`, with its node above at row `≥ τ`, and let its equality search land at the
root with an equal value. Then the copy's equality search lands at `m` itself. -/
theorem top_lands (hLast : 1 < last) {copies : Nat}
    (hCopies : 0 < copies) (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    {parent : (Frame.ofMountain p.reduced).Node}
    (hParent : (Frame.ofMountain p.reduced).P execution.source = some parent)
    {rc : Cell}
    (hf : findParentAux p.reduced ((Frame.ofMountain p.reduced).value execution.source + 1)
      execution.source.1.val (Frame.ref execution.source) = .ok p.root)
    (hrc : cellAt p.reduced p.root = .ok rc)
    (hv : rc.value = (Frame.ofMountain p.reduced).value execution.source)
    (hRowLow : (Frame.ofMountain p.reduced).height execution.source < p.lastTop.row)
    (hUpperHigh : ∀ upper, (Frame.ofMountain p.reduced).upper execution.source = some upper →
      p.lastTop.row ≤ (Frame.ofMountain p.reduced).height upper)
    (hRef : Frame.ref node = execution.copy.outputRef)
    (hBlock : origin.block = 1)
    (hSourceColumn : execution.source.1.val = p.reduced.size - 1) :
    (Frame.ofMountain result).height node < p.lastTop.row ∧
    (Frame.ofMountain result).value node = (Frame.ofMountain p.reduced).value execution.source ∧
    findParentAux result ((Frame.ofMountain result).value node + 1) node.1.val (Frame.ref node) =
      .ok (Frame.ref execution.source) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain result
  have hNormal := build_normal_of_success p.reduced_build
  have hF := hNormal.toOrdered
  obtain ⟨q, z, hQ, path, hzr, _, hPz⟩ :=
    WyPto.Chain.eqAt_frame_path hF execution.source parent hParent hf hrc hv
  have hzColumn : z.1.val = p.root.column := congrArg Ref.column hzr
  have hFixed : parent.1.val < p.root.column :=
    (Frame.P_column_lt hF hPz).trans_eq hzColumn
  have hRead := Canonical.cellAt_of_frame_node result node
  rw [hRef, execution.copy.output_read] at hRead
  have hRow : G.height node = execution.copy.read.outputCell.row :=
    congrArg Cell.row (Except.ok.inj hRead).symm
  have hLow : G.height node < p.lastTop.row := by
    rw [hRow]
    exact execution.copy.row_lt_lastTop hLast hRowLow
  have hUpper : ∀ upper, F.upper execution.source = some upper → G.height node < F.height upper :=
    fun upper hu => hLow.trans_le (hUpperHigh upper hu)
  refine ⟨hLow, ?_⟩
  by_cases hqz : q = z
  · subst hqz
    exact execution.highest_root_lands hLast hCopies hRun hParent hFixed hQ hzr hRef hBlock
      hSourceColumn hUpper
  · have hRight : p.root.column < q.1.val := by
      cases path with
      | refl _ => exact absurd rfl hqz
      | cons hp rest =>
        have h1 := Frame.P_column_lt hF hp
        have h2 := rest.column_le hF
        omega
    exact execution.root_record_lands hLast hCopies hRun hParent hFixed hQ hRight hzColumn path
      hPz hLow hRef hBlock hSourceColumn hUpper

end ExecutedNodeCopy
end OmegaY.Expansion

#print axioms OmegaY.Expansion.ExecutedNodeCopy.root_record_lands
#print axioms OmegaY.Expansion.ExecutedNodeCopy.highest_root_lands
#print axioms OmegaY.Expansion.ExecutedNodeCopy.top_lands
