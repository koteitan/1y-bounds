import WyPto.Tie.TieOne
import WyPto.Tie.PhysicalRoot

/-!
# The tie for `v(m) = 1` with a marked `q = Q(m)`

`m` is the top of column `x₀` with value `1`, and `q = Q(m)` is a marker right of the root
column `c_r`. Then:

* the row `y` of `m` is the row of `q` (`marked_frontier_cut_eq`: the node above a marker is at
  `bump(row, 0)`), which is the root row `C₀`;
* the copy `ψ(m)` is not raised (every marker of column `x₀` below `m` has a cap at most `C₀`);
* `Q(ψ(m))` is the physical copy `φ(q)` (both are the frontier of their column at row `C₀`);
* the `P` path from `φ(q)` follows the physical copies of the markers on the path from `q` to the
  root (`recorded_physical_path`), and the last one has the node of column `x₀` at row `C₀`,
  which is `m`, as its raw parent (`raw_parent_low_row`).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

/-- The last marker on a `P` path from a marker to the root column. -/
theorem marker_path_last {f : List Nat} {l : Nat} (p : Preparation f l)
    {q z : (Frame.ofMountain p.reduced).Node}
    (hzCol : z.1.val = p.root.column)
    (hq : BucketMem p.marked q.1.val (Frame.ref q)) (hqRight : p.root.column < q.1.val)
    (path : Frame.ParentPath (Frame.ofMountain p.reduced) q z) :
    ∃ qk : (Frame.ofMountain p.reduced).Node,
      Frame.ParentPath (Frame.ofMountain p.reduced) q qk ∧
      (Frame.ofMountain p.reduced).P qk = some z ∧
      BucketMem p.marked qk.1.val (Frame.ref qk) ∧ p.root.column < qk.1.val := by
  have hNormal := build_normal_of_success p.reduced_build
  obtain ⟨root, hRootRef, _⟩ := Canonical.frame_node_of_cellAt p.restored_root
  have hMarkers : markers p.reduced (Frame.ref root) = .ok p.marked := by
    simpa only [hRootRef] using p.markers_built
  have hRootCol : root.1.val = p.root.column := congrArg Ref.column hRootRef
  induction path with
  | refl _ => omega
  | @cons u q1 w hp rest ih =>
    by_cases h1 : p.root.column < q1.1.val
    · obtain ⟨hq1, _⟩ := build_marked_parent p.reduced_build hMarkers hp hq (by omega)
      obtain ⟨qk, hpath, hP, hm, hr⟩ := ih hzCol hq1 h1
      exact ⟨qk, .cons hp hpath, hP, hm, hr⟩
    · rcases rest.eq_or_column_lt hNormal.toOrdered with he | hlt
      · subst he
        exact ⟨u, .refl u, hp, hq, hqRight⟩
      · omega

/-- **`HypTieOneMk` holds.** -/
theorem hypTieOneMk_holds : HypTieOneMk := by
  intro f l hl p nodesX ks cX hX hks hcX hval hPat node origin execution hL hs1 hs2 hRef hBlock
    hSC q hQ hqRight hqm
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  have hNormal := build_normal_of_success p.reduced_build
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  have hPres := p.expandDiagram_reduced_preserved hl (by decide) hRun
  let m := execution.source
  have hmRef : Frame.ref m = ⟨f.length, ks⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell m = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced m
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value m = cX'.value := congrArg Cell.value hmCell
  have hmHeight : F.height m = cX'.row := congrArg Cell.row hmCell
  have hmReal : Frame.Real m := by
    show 0 < execution.source.2.val
    rw [hs2]
    exact hks
  have hm1 : 1 ≤ cX'.value := by
    have h1 := hNormal.real_positive m hmReal
    change 0 < F.value m at h1
    rw [hmValue] at h1
    exact h1
  have hv1 : cX'.value = 1 := by omega
  have hTopF : F.upper m = none := by
    cases hU' : F.upper m with
    | none => rfl
    | some up =>
      obtain ⟨par, hPar, _⟩ := hNormal.upper_step m up hmReal hU'
      have h1 := Frame.P_value hNormal.toOrdered hPar
      change 0 < F.value par ∧ F.value par < F.value m at h1
      rw [hmValue] at h1
      omega
  have hf' : findParentAux p.reduced 2 m.1.val (Frame.ref m) = .ok p.root := by
    have h1 := hf
    rw [hv1] at h1
    rw [hmRef, hs1]
    exact h1
  obtain ⟨q', z, hQ', path, hzr, hz1⟩ := source_two_path hNormal.toOrdered m hmReal hf'
  have hqq : q' = q := Option.some.inj (hQ'.symm.trans hQ)
  subst hqq
  have hzCell : F.cell z = p.rootCell := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced z
    rw [hzr, p.restored_root] at h1
    exact (Except.ok.inj h1).symm
  have hzH : F.height z = p.rootCell.row := congrArg Cell.row hzCell
  have hzCol : z.1.val = p.root.column := congrArg Ref.column hzr
  have hLocal := weakLocal_of_ordered p.reduced_valid.toOrdered p.reduced_valid.left_sources
  have hMarkers : markers p.reduced (Frame.ref z) = .ok p.marked := by
    rw [hzr]
    exact p.markers_built
  have hmCol : m.1.val = f.length := hs1
  have hqReal : Frame.Real q' := Frame.Q_real hNormal.toOrdered hmReal hQ
  -- the row of `q` is the root row
  have hqH : F.height q' = p.rootCell.row := by
    obtain ⟨_, ⟨lc, li⟩, _, hlowCol, hlowIdx, _, hlowH⟩ :=
      (markers_real_member_iff_parentPath hNormal hLocal hMarkers hqReal).mp hqm
    dsimp only at hlowCol hlowIdx
    subst hlowCol
    have h1 : F.height (⟨z.1, li⟩ : F.Node) ≤ F.height z :=
      (hNormal.rows_strict z.1).le_iff_le.mpr hlowIdx
    have h2 := path.height_le hNormal.toOrdered
    rw [hzH] at h1 h2
    exact le_antisymm (hlowH.trans_le h1) h2
  -- the effective copy of `q`
  have hBefore : q'.1.val < origin.sourceColumn + 1 := by
    have h1 := Frame.Q_column_lt hNormal.toOrdered hQ
    omega
  obtain ⟨qCopyA⟩ := origin.after_state.prior_effective_occurrence origin.after_history hl hqRight
    hBefore
  -- the row of `m` is the row of `q`
  have hCutY : (1 : Row) ≤ F.height m := Frame.one_le_height hNormal.toOrdered hmReal
  have hFrontQ : Frame.frontierAt (build_normal_of_success p.reduced_build).toOrdered
      (F.height m) hCutY q'.1 = q' :=
    Frame.frontierAt_eq_of_upper_barrier _ hCutY (Frame.Q_height_le hNormal.toOrdered hQ)
      (fun up hup => Frame.Q_upper_gt hNormal.toOrdered hQ hup)
  have hyq : F.height m = F.height q' := qCopyA.marked_frontier_cut_eq hqm hCutY hFrontQ
  have hyC : cX'.row = p.rootCell.row := by rw [← hmHeight, hyq, hqH]
  -- `m` is not a marker
  have hUnm : m.2.val ∉ (p.marked[m.1.val]?.getD []).map Ref.index := by
    intro hmk
    obtain ⟨marker, hMarker, hi⟩ := List.mem_map.mp hmk
    have hRef' : marker = Frame.ref m := congrArg₂ Ref.mk (p.marker_iff.mp hMarker).1 hi
    obtain ⟨par, hPar, _, _⟩ := p.real_marker_parent hmReal (hRef' ▸ hMarker)
    have h1 := Frame.P_value hNormal.toOrdered hPar
    change 0 < F.value par ∧ F.value par < F.value m at h1
    rw [hmValue] at h1
    omega
  -- `ψ(m)` is not raised
  have hStat : execution.copy.read.outputCell.row = F.height m := by
    rw [execution.copy.read.output_row]
    have hMkLt : execution.copy.read.marker.index < m.2.val := by
      apply lt_of_le_of_ne execution.copy.read.marker_before
      intro he
      exact hUnm (he ▸ List.mem_map.mpr
        ⟨execution.copy.read.marker, execution.copy.read.marker_mem, rfl⟩)
    have hCurLt : (execution.copy.data.marker_data execution.copy.read.marker
        execution.copy.read.marker_mem).current.row < F.height m :=
      execution.copy.data.source_valid.rows_strict _ _ _ _
        (execution.copy.data.marker_data execution.copy.read.marker
          execution.copy.read.marker_mem).current_at
        execution.copy.read.source_at hMkLt
    rcases execution.copy.state.marker_source_transport hl execution.copy.data
        execution.copy.read.marker_mem (node := m) rfl execution.copy.read.marker_before with
      ⟨_, hFixed⟩ | ⟨index, a, _, _, hInside | ⟨_, hFixed⟩⟩
    · exact hFixed
    · exfalso
      have hmLtCap := hInside.2.2
      have hRootRow := a.root_row
      by_cases hIdx : index = p.root.index
      · have hEq : a.root = z := Executable.ref_injective F (by rw [a.root_ref, hzr, hIdx])
        rw [hEq, hzH] at hRootRow
        rw [← hRootRow, hmHeight, hyC] at hCurLt
        exact lt_irrefl _ hCurLt
      · have hlt : index < p.root.index := lt_of_le_of_ne a.root_prefix hIdx
        obtain ⟨nodes, hColumn, hRootAt⟩ := cellAt_ok_iff.mp p.initial_root
        have hb := a.higher_prefix_barrier nodes p.root.index p.rootCell hColumn hlt le_rfl hRootAt
        rw [hmHeight, hyC] at hmLtCap
        exact absurd (lt_of_lt_of_le hmLtCap hb) (lt_irrefl _)
    · exact hFixed
  -- `ψ(m)` is real
  have hNodeReal : Frame.Real node := by
    have hpos : 0 < G.value node := by
      have h1 := (execution.copy.top_of_source_top hl hTopF).2
      have hRead := Canonical.cellAt_of_frame_node R node
      rw [hRef, execution.copy.output_read] at hRead
      have h2 : G.cell node = execution.copy.read.outputCell := (Except.ok.inj hRead).symm
      change 0 < (G.cell node).value
      rw [h2, h1]
      decide
    exact Frame.real_of_value_pos hValid.toOrdered hpos
  -- `Q(ψ(m))` is the physical copy of `q`
  obtain ⟨physQ⟩ := qCopyA.physical_marker_read hqm
  let physQR : PhysicalMarkerRead (qCopyA.extend origin.preserved) :=
    ⟨physQ.index, physQ.cell, physQ.output_at, physQ.source_row⟩
  obtain ⟨aS, aC, hASRef, _, hAQ, _, hACcol, hCut, hFront⟩ :=
    execution.copy.candidate_frontier hl hValid hUnm hQ hqRight.le
  obtain ⟨phiN, hphiRef, hphiCell⟩ := Canonical.frame_node_of_cellAt physQR.output_read
  have hphiCol : phiN.1 = aC.1 := Fin.ext (by
    have h1 := congrArg Ref.column hphiRef
    have h2 := physQR.source_column
    change phiN.1.val = _ at h1
    rw [h1, h2, hACcol])
  have hphiH : G.height phiN = execution.copy.read.outputCell.row := by
    show (G.cell phiN).row = _
    rw [hphiCell, physQR.source_row, hStat, hyq]
  have hACeq : aC = phiN := by
    have h1 := Frame.frontierAt_of_height_eq hValid.toOrdered hCut hphiH
    rw [hphiCol] at h1
    exact hFront.symm.trans h1
  have hAS : aS = node := Executable.ref_injective G (hASRef.trans hRef.symm)
  rw [hAS, hACeq] at hAQ
  have hphiReal : Frame.Real phiN := Frame.Q_real hValid.toOrdered hNodeReal hAQ
  -- the marker path from `q` to the root
  obtain ⟨qk, hpathK, hPK, hqkM, hqkRight⟩ := marker_path_last p hzCol hqm hqRight path
  have hqkBefore : qk.1.val < origin.sourceColumn + 1 := by
    have h1 := hpathK.column_le hNormal.toOrdered
    omega
  have hqkH : F.height qk = p.rootCell.row := by
    have h1 := hpathK.height_le hNormal.toOrdered
    have h2 := (Frame.ParentPath.cons hPK (.refl z)).height_le hNormal.toOrdered
    rw [hqH] at h1
    rw [hzH] at h2
    exact le_antisymm h1 h2
  obtain ⟨qkCopyA⟩ := origin.after_state.prior_effective_occurrence origin.after_history hl
    hqkRight hqkBefore
  obtain ⟨physK⟩ := qkCopyA.physical_marker_read hqkM
  have hRawA := origin.after_state.recorded_physical_path origin.after_history hl hpathK hqm
    hqkRight hBefore physQ physK
  have hRawR := hRawA.preserve origin.preserved
  let physKR : PhysicalMarkerRead (qkCopyA.extend origin.preserved) :=
    ⟨physK.index, physK.cell, physK.output_at, physK.source_row⟩
  obtain ⟨reference, lowCell, hEdge, hRefCol, hLowRead, hLowRow⟩ :=
    physKR.raw_parent_low_row hl hqkM hPK
  -- the raw parent of the last physical copy is `m`
  let mR := hPres.mapNode m
  have hmRRef : Frame.ref mR = ⟨f.length, ks⟩ := (hPres.mapNode_ref m).trans hmRef
  have hmRH : G.height mR = cX'.row := by
    show (G.cell mR).row = _
    rw [hPres.mapNode_cell m]
    exact hmHeight
  obtain ⟨rN, hrRef, hrCell⟩ := Canonical.frame_node_of_cellAt hLowRead
  have hrCol : rN.1 = mR.1 := Fin.ext (by
    have h1 : rN.1.val = reference.column := congrArg Ref.column hrRef
    have h2 : mR.1.val = f.length := congrArg Ref.column hmRRef
    rw [h1, h2, hRefCol, hzCol, hBlock]
    omega)
  have hrH : G.height rN = G.height mR := by
    rw [hmRH, hyC]
    show (G.cell rN).row = _
    rw [hrCell, hLowRow, hqkH]
  have hrEq : rN = mR := by
    obtain ⟨rc, ri⟩ := rN
    dsimp only at hrCol
    subst hrCol
    have hi : ri = mR.2 := (hValid.toOrdered.rows_strict mR.1).injective hrH
    subst hi
    rfl
  have hRefEq : reference = ⟨f.length, ks⟩ := by
    rw [← hrRef, hrEq, hmRRef]
  subst hRefEq
  have hRawFull : RawRefPath R physQR.outputRef ⟨f.length, ks⟩ :=
    hRawR.trans (RawRefPath.cons hEdge (.refl _))
  have hpath : Frame.ParentPath G phiN mR :=
    RawRefPath.toParentPath hValid.toOrdered (bound := R.size)
      (fun nd _ hr => expandDiagram_rawParent_eq_P hLegal hRun hr) hRawFull hphiRef
      (by rw [hmRRef]) hphiReal phiN.1.isLt
  exact ⟨phiN, mR, hAQ, hpath, hmRRef⟩

/-- **Top theorem with the leaves `Hyp66pos`, `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_TR_tie (h66 : Hyp66pos) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_oneMk_TR h66 hypTieOneMk_holds htr

end WyPto.Chain

#print axioms WyPto.Chain.marker_path_last
#print axioms WyPto.Chain.hypTieOneMk_holds
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_TR_tie
