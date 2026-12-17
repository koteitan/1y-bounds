import WyPto.Tie.TieLow
import WyPto.Tie.PhysicalNoEq

/-!
# (γ) for the marker copies below `ψ(m)`: the leaf `HypTieMarker` is proved

A node `u` of column `L` below `ψ(m)` at the row of a marker `μ = (x₀, i)` of the source column is
the physical copy of `μ` (Phyrion's `physical_occurrence`). Its row is below `τ`, so `i ≤ k_s`
(maximality of `k_s`), and `i ≠ k_s` because `m` is not a marker. So `1 ≤ i < k_s`, the source
`μ` has no equality (first part of `EqPattern`), and `physical_noeq` gives none at `u`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open WyPto.Mountain

theorem hypTieMarker_holds : HypTieMarker := by
  intro f l hl p nodesX ks cX hX hks hcX hPat node origin execution hL hs1 hs2 hRef hBlock hSC
    read hread hNodeLow u hu1 hj1 hjlt marker hm hrow
  let R := p.spliceMountain hl 2
  let G := Frame.ofMountain R
  let F := Frame.ofMountain p.reduced
  have hLegal := build_success_legal p.initial_build
  have hRun : expandDiagram (f ++ [l]) 2 = .ok R := p.expandDiagram_eq_spliceMountain hl (by decide)
  have hValid := expandDiagram_valid_of_success hLegal hRun
  have hNormal : F.Normal := build_normal_of_success p.reduced_build
  -- maximality of `ks` and `m` unmarked (as in `hypTieRest_of_below`)
  obtain ⟨cX', hcX', hf, hqc, hv, _⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  obtain ⟨nodes', k, hX', hk, hPat', hmax⟩ := source_eqPattern_max p hl
  have hn : nodes' = nodesX := Option.some.inj (hX'.symm.trans hX)
  rw [hn] at hPat' hmax
  have hkk : k = ks := eqPattern_unique hPat' hPat hk hks
  subst hkk
  have hmRef : Frame.ref execution.source = ⟨f.length, k⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell execution.source = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced execution.source
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value execution.source = cX'.value := congrArg Cell.value hmCell
  have hunm : ¬ BucketMem p.marked f.length ⟨f.length, k⟩ := by
    by_cases hval : cX'.value ≤ 1
    · intro hb
      have hmReal : Frame.Real execution.source := by
        show 0 < execution.source.2.val
        rw [hs2]
        exact hks
      have hb' : BucketMem p.marked execution.source.1.val (Frame.ref execution.source) := by
        rw [hs1, hmRef]
        exact hb
      obtain ⟨par, hPar, _, _⟩ := p.real_marker_parent hmReal hb'
      have h1 := Frame.P_value hNormal.toOrdered hPar
      rw [hmValue] at h1
      omega
    obtain ⟨parent, hParent⟩ := hNormal.parent_exists (by rw [hmValue]; omega)
    have hf' : findParentAux p.reduced (F.value execution.source + 1) execution.source.1.val
        (Frame.ref execution.source) = .ok p.root := by
      rw [hmValue, hmRef, hs1]
      exact hf
    obtain ⟨q, z, hQ, hpath, hzr, _, hPz⟩ := eqAt_frame_path hNormal.toOrdered execution.source parent
      hParent hf' hqc (by rw [hmValue]; exact hv)
    have hzc : z.1.val = p.root.column := congrArg Ref.column hzr
    have hFixed : parent.1.val < p.root.column := by
      have := Frame.P_column_lt hNormal.toOrdered hPz
      omega
    have := p.fixed_parent_not_marked hParent hFixed
    rw [hs1, hmRef] at this
    exact this
  -- the physical occurrence at `u` (as in Phyrion's `physical_occurrence`)
  let Ou := origin.retarget u hu1
  have hm' : marker ∈ Ou.data.bucket := hm
  let md := Ou.data.marker_data marker hm'
  let sourceColumn : Fin F.width := ⟨Ou.sourceColumn, Ou.source_bound⟩
  have hLength : F.length sourceColumn = Ou.data.sources.size :=
    congrArg Array.size (Array.getElem?_eq_some_iff.mp Ou.source_read).2
  have hi : marker.index < F.length sourceColumn := by
    rw [hLength]
    exact (Array.getElem?_eq_some_iff.mp md.current_at).1
  let source : F.Node := ⟨sourceColumn, ⟨marker.index, hi⟩⟩
  have hSourceRead : Canonical.cellAt p.reduced (Frame.ref source) = .ok md.current :=
    cellAt_ok_iff.mpr ⟨Ou.data.sources, Ou.source_read, md.current_at⟩
  have hSourceCell : F.cell source = md.current :=
    Except.ok.inj ((Canonical.cellAt_of_frame_node p.reduced source).symm.trans hSourceRead)
  have hSourceAt : Ou.data.sources[source.2.val]? = some (F.cell source) := by
    rw [hSourceCell]
    exact md.current_at
  obtain ⟨hNoPremature, hPP, hPL⟩ := Ou.state.column_data_parent_inputs hl Ou.source_bound Ou.data
  obtain ⟨read'⟩ := Ou.data.effective_copy_read hPP hPL hNoPremature Ou.copy_run hSourceAt
  let copy : EffectiveCopyOccurrence p Ou.block Ou.start Ou.references source R := {
    before := Ou.before
    column := Ou.column
    state := Ou.state
    data := Ou.data
    read := read'
    preserved := Ou.preserved }
  have hSourceRow : G.height u = F.height source := hrow.trans (congrArg Cell.row hSourceCell).symm
  let physical : PhysicalMarkerRead copy := {
    index := u.2.val
    cell := G.cell u
    output_at := Ou.node_read
    source_row := hSourceRow }
  let ex : ExecutedNodeCopy Ou := ⟨source, rfl, copy, rfl, rfl⟩
  have hReal : Frame.Real u := hj1
  have hSourceReal : Frame.Real source := by
    by_contra hn
    have hIndex : source.2.val = 0 := by change ¬ 0 < source.2.val at hn; omega
    have hPhantom : F.cell source = phantom := by
      change F.cells source.1 source.2 = phantom
      have he : source.2 = ⟨0, hIndex ▸ source.2.isLt⟩ := Fin.ext hIndex
      rw [he]
      exact hNormal.toOrdered.phantom _ _
    have hPositive := Frame.one_le_height hValid.toOrdered hReal
    rw [hSourceRow, Frame.height, hPhantom] at hPositive
    exact (not_le_of_gt Row.zero_lt_one) hPositive
  have hMarkerRef : Frame.ref source = marker :=
    congrArg₂ Ref.mk (Ou.data.marker_columns marker hm').symm rfl
  have hMarkedSource : BucketMem p.marked source.1.val (Frame.ref source) := by
    change Frame.ref source ∈ Ou.data.bucket
    simpa only [hMarkerRef] using hm'
  have hRefU : Frame.ref u = physical.outputRef := by
    change (⟨u.1.val, u.2.val⟩ : Ref) = ⟨Ou.before.size, u.2.val⟩
    exact congrArg (fun c => Ref.mk c u.2.val) Ou.target_column.symm
  -- the source index is below `k`
  have hcol : source.1.val = f.length := hSC
  have hSources : Ou.data.sources = nodesX := by
    have h2' : p.reduced[Ou.sourceColumn]? = some nodesX := by
      change p.reduced[origin.sourceColumn]? = some nodesX
      rw [hSC]
      exact hX
    exact Option.some.inj (Ou.source_read.symm.trans h2')
  have hcur : nodesX[marker.index]? = some md.current := by
    rw [← hSources]
    exact md.current_at
  have hrows : ∀ (w : G.Node), w.1 = node.1 → w.2.val < node.2.val →
      (G.cell w).row < (G.cell node).row := by
    intro w hw1 hw2
    obtain ⟨wc, wi⟩ := w
    dsimp only at hw1 hw2 ⊢
    subst hw1
    exact hValid.toOrdered.rows_strict node.1 (show wi < node.2 from hw2)
  have hle : marker.index ≤ k := hmax marker.index md.current hcur
    (by have h := (hrows u hu1 hjlt).trans hNodeLow; rw [hrow] at h; exact h)
  have hne : marker.index ≠ k := by
    intro he
    apply hunm
    have hsr : Frame.ref source = ⟨f.length, k⟩ := congrArg₂ Ref.mk hSC he
    have h := hMarkedSource
    rw [hsr, hcol] at h
    exact h
  have hlt : marker.index < k := lt_of_le_of_ne hle hne
  have hNo : NoEqAt p.reduced source := by
    intro r' rc' hf'' hrc'
    have hvs : F.value source = md.current.value := congrArg Cell.value hSourceCell
    have hsr : Frame.ref source = ⟨f.length, marker.index⟩ := congrArg₂ Ref.mk hSC rfl
    rw [hvs, hcol, hsr] at hf''
    rw [hvs]
    exact hPat.1 marker.index md.current hSourceReal hlt hcur r' rc' hf'' hrc'
  exact ex.physical_noeq hl hRun physical hSourceReal hMarkedSource hRefU hNo

/-- **Top theorem: the leaves are `Hyp66pos`, `HypTieOne` and `HypTRw`.** -/
theorem omegaType_eq_weak_of_66pos_one_TR (h66 : Hyp66pos) (h1 : HypTieOne) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_marker_TR h66 hypTieMarker_holds h1 htr

end WyPto.Chain

#print axioms WyPto.Chain.hypTieMarker_holds
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_one_TR
